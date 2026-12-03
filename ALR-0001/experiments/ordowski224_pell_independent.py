"""Check both interior placements at the Pell height with a relaxed prefix search.

Uses Python 3 and SymPy 1.14. The LMM routine is also used by the main verifier's
orbit comparison. The orbit traversal, prime source, prefix tests and terminal
checks in this file do not import the main verifier.
"""

import argparse
from bisect import bisect_left
from collections import Counter
from functools import cache
from math import gcd, isqrt, prod

from sympy import primerange
from sympy.solvers.diophantine.diophantine import diop_DN


HEIGHT_BITS = 7400
Q_LIMIT = 2**19
MODULI = tuple(int(prime) for prime in primerange(3, 181))


def positive_points(k, limit):
    """Follow each LMM representative in both unit directions on the y>0 branch."""
    u, v = map(int, diop_DN(k, 1)[0])
    if u <= 1 or v <= 0 or u*u-k*v*v != 1:
        raise ArithmeticError(f"Invalid positive norm-one unit for K={k}")
    points = set()
    for xi, yi in diop_DN(k, 4-k):
        for sign in (-1, 1):
            x, y = abs(int(xi)), abs(int(yi))
            if y <= 0 or x*x-k*y*y != 4-k:
                raise ArithmeticError(f"Invalid norm representative for K={k}")
            # On the outward half of the orbit, |x| and y grow strictly.
            # The inward half may still enter the range from above its top.
            while y <= limit or sign*x < 0:
                if x and y <= limit:
                    points.add((abs(x), y))
                x, y = u*x + sign*k*v*y, u*y + sign*v*x
    return points


def eligible_prefixes(k, primes):
    """Enumerate q using the necessary squared inequalities without radicals."""
    for p in primes[:bisect_left(primes, 2047)]:
        small, large = sorted(((8*p)**2, k*((p+1)//2)**2))

        def feasible(t):
            return large*t*t < small*(t+1)**2

        if feasible(Q_LIMIT):
            raise ArithmeticError(f"Second-prime bound failed for K={k}, p={p}")
        if not feasible(p+2):
            continue
        lo, hi = p+2, Q_LIMIT
        while lo+1 < hi:
            middle = (lo+hi)//2
            if feasible(middle):
                lo = middle
            else:
                hi = middle
        qs = primes[bisect_left(primes, p+2):bisect_left(primes, hi)]
        if qs:
            yield p, qs, prod(qs)


@cache
def allowed_counts(ell, e, t):
    """Possible A(r^e)*(s+1) (mod ell) when r^e*s=t != 0 (mod ell)."""
    values = set()
    for residue in range(1, ell):
        # Evaluate the integer-valued square-count polynomial on an odd lift.
        # This works also at residue -1, where division by r+1 would fail.
        lift = residue if residue % 2 else ell+residue
        s = t*pow(residue, -e, ell) % ell
        correction = 2*lift+1 if e % 2 else lift+2
        square_count, rem = divmod(lift**(e+1)+correction, 2*(lift+1))
        if rem:
            raise ArithmeticError("Nonintegral polynomial on an odd lift")
        values.add(square_count*(1+s) % ell)
    return values


def possible_third(t, double_count, q):
    for e in range(2, 26):
        if (q+2)**(e+1) >= t:
            break
        # Omitting ell dividing t relaxes the test, and requires no inversion of zero.
        if all(t % ell == 0 or double_count % ell in allowed_counts(ell, e, t % ell)
               for ell in MODULI):
            return True
    return False


def possible_second(core, count, p, q):
    t = core
    e = 0
    while t % q == 0:
        t //= q
        e += 1
    aq = 1 + sum(q**j*(q-1)//2 for j in range(e-1, -1, -2))
    residual, rem = divmod(count, aq*((p+1)//2))
    if rem:
        return False
    total = 4*residual-t-1
    if total <= 2*q:
        return False
    delta = total*total-4*t
    if delta < 0:
        return False
    d = isqrt(delta)
    return d*d == delta and (total-d) % 2 == 0 and q < (total-d)//2 < (total+d)//2


def scan(first, stop, bits):
    primes = [int(p) for p in primerange(3, Q_LIMIT)]
    counts = Counter()
    for k in range(first, stop):
        if isqrt(k)**2 == k:
            continue
        counts['quotients'] += 1
        rows = list(eligible_prefixes(k, primes))
        points = positive_points(k, 2**bits-1)
        counts['pell_points'] += len(points)
        for x, y in points:
            if x % 4 != 2 or y % 2 != 1:
                continue
            n, a = x//2, (y+1)//2
            if n < 3*5**2*7*11:
                continue
            for p, qs, product in rows:
                if n % p or n % (p*p) == 0:
                    continue
                core = n//p
                divisors = gcd(core, product)
                if divisors == 1:
                    continue
                for q in qs:
                    if divisors % q:
                        continue
                    # Test every admissible pair of prime divisors, even when
                    # p,q are not the two smallest prime divisors of n.
                    if core % (q*q) == 0:
                        counts['second_prefixes'] += 1
                        if possible_second(core, a, p, q):
                            raise ArithmeticError(f"Unresolved second placement: K={k}, p={p}, q={q}, x={x}, y={y}")
                    else:
                        f, h = (4*p*q)**2, k*((p+1)*(q+1)//4)**2
                        if p >= 1023 or f >= h or h*(q+1)**2 >= f*(q+2)**2:
                            continue
                        counts['third_prefixes'] += 1
                        residual, rem = divmod(a, (p+1)*(q+1)//4)
                        if rem == 0 and possible_third(core//q, 2*residual, q):
                            raise ArithmeticError(f"Unresolved third placement: K={k}, p={p}, q={q}, x={x}, y={y}")
    return counts


def self_check():
    for k in range(5, 256):
        if isqrt(k)**2 == k:
            continue
        expected = set()
        for y in range(1, 2049):
            x2 = k*y*y+4-k
            x = isqrt(x2)
            if x*x == x2:
                expected.add((x, y))
        if positive_points(k, 2048) != expected:
            raise ArithmeticError(f"Positive norm-point comparison failed at K={k}")
    for e in range(2, 26):
        p, q, r, s = 3, 5, 7, 17
        aq = 1 + sum(q**j*(q-1)//2 for j in range(e-1, -1, -2))
        ar = 1 + sum(r**j*(r-1)//2 for j in range(e-1, -1, -2))
        if not possible_second(q**e*r*s, aq*((p+1)*(r+1)*(s+1)//8), p, q):
            raise ArithmeticError("Second-position positive control failed")
        if not possible_third(r**e*s, ar*(s+1), q):
            raise ArithmeticError("Third-position positive control failed")
    print("Direct norm points through y=2048 and positive controls for e=2..25 agree.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first-k', type=int, default=5)
    parser.add_argument('--stop-k', type=int, default=256)
    parser.add_argument('--bits', type=int, default=HEIGHT_BITS)
    parser.add_argument('--self-check', action='store_true')
    args = parser.parse_args()
    if args.self_check:
        self_check()
    else:
        if not (5 <= args.first_k < args.stop_k <= 256 and 1 <= args.bits <= HEIGHT_BITS):
            parser.error("Expected a subinterval of [5,256) and a height of 1..7400 bits")
        result = scan(args.first_k, args.stop_k, args.bits)
        print(f"K in [{args.first_k},{args.stop_k}), 0 < y < 2^{args.bits}")
        for key in ('quotients', 'pell_points', 'second_prefixes', 'third_prefixes'):
            print(f"{key} = {result[key]}")
        print("unresolved_pairs = 0")
        print("The exceptional core 525 is checked separately in the primary proof.")
