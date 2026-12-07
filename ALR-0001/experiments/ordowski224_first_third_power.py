"""Bounded exact Pell scan for p^e*q*r^f*s with p<q<r<s and e,f>=2."""
import argparse
from bisect import bisect_right
from collections import Counter
from math import isqrt

from ordowski224 import passes_discriminant, prime_power, prime_sieve
from ordowski224_pell import PrimeBlock, orbit_points, pell_points


def strip_power(n, p):
    exponent = 0
    while n % p == 0:
        exponent += 1
        n //= p
    return n, exponent


def third_prime_bound(F, H, radical_free=False):
    """Inclusive upper bound from the strict inequality H*r^2 < F*(r+1)^2."""
    if not radical_free:
        return (F + isqrt(F*H))//(H-F)
    lo, hi = 0, (2*H+H-F-1)//(H-F)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if H*mid**2 < F*(mid+1)**2:
            lo = mid
        else:
            hi = mid
    return lo


def exact_bounds(radical_free):
    """Enumerate the finite (p,K,parity,q) domains and bound r and the limiting numerator."""
    q_bound = 1604277
    primes = prime_sieve(q_bound+1)[1]
    max_r, max_numerator, max_p, max_q, cells = 0, 0, 0, 0, 0
    for p in primes[:bisect_right(primes, 2046)]:
        F = (16*(p+1))**2
        for k in range(5, 456):
            H = k*p*p
            if (F <= H or isqrt(k)**2 == k or k*(p+1)**8 <= 256*p**8
                    or not passes_discriminant(p, 2, k)):
                continue
            for start, correction in ((2, p+2), (3, 2*p+1)):
                first = p**(start+1)
                while F*first**2 <= H*(first+correction)**2:
                    first *= p*p
                U, G = F*first**2, H*(first+correction)**2
                cap = (6*U-1)//(U-G)-1
                if cap > q_bound:
                    raise ArithmeticError("Previous second-prime bound failed")
                for q in primes[bisect_right(primes, p):bisect_right(primes, cap)]:
                    if not passes_discriminant(q, 1, k) or (q+1)//2 % p == 0:
                        continue
                    f, g = (16*(p+1)*q)**2, k*(p*(q+1))**2
                    if f >= g:
                        power = first
                        if f*power**2 >= g*(power+correction)**2:
                            continue
                        while f*(power*p*p)**2 < g*(power*p*p+correction)**2:
                            power *= p*p
                        f, g = f*power**2, g*(power+correction)**2
                    r = third_prime_bound(f, g, radical_free)
                    if r < q+2:
                        continue
                    cells += 1
                    max_p, max_q, max_r = max(max_p, p), max(max_q, q), max(max_r, r)
                    max_numerator = max(max_numerator, 8*q*(p+1)*(r+1))
    if max_p >= 2**9 or max_q >= 2**18 or max_r >= 2**33 or max_numerator >= 2**59:
        raise ArithmeticError("Refined height certificate failed")
    return cells, max_p, max_q, max_r, max_numerator


def orbit_seeds(first, stop, eligible=None):
    """Print the first positive point on each generalized Pell orbit."""
    from sympy.solvers.diophantine.diophantine import diop_DN

    for k in range(first, stop):
        if isqrt(k)**2 == k or (eligible is not None and k not in eligible):
            continue
        u, v = map(int, diop_DN(k, 1)[0])
        seeds = set()
        for xi, yi in diop_DN(k, 4-k):
            for x in (abs(int(xi)), -abs(int(xi))):
                y = abs(int(yi))
                while x <= 0:
                    x, y = u*x+k*v*y, v*x+u*y
                while u*x-k*v*y > 0:
                    x, y = u*x-k*v*y, u*y-v*x
                seeds.add((x, y))
        print(k, u, v, len(seeds))
        for x, y in sorted(seeds):
            print(x, y)


def scan(bits, trial_cap, cross, first=5, stop=456):
    q_bound = 1604277
    primes = PrimeBlock(prime_sieve(max(q_bound, trial_cap)+1)[1])
    counts = Counter(quotients=0, points=0, prefixes=0, unresolved_r=0, survivors=0)
    for k in range(first, stop):
        if isqrt(k)**2 == k:
            continue
        counts['quotients'] += 1
        points = pell_points(k, (1 << bits)-1)
        if cross:
            points = list(points)
            alternate = orbit_points(k, (1 << bits)-1)
            if len(points) != len(alternate) or set(points) != alternate:
                raise ArithmeticError(f'Pell enumerators disagree at K={k}')
        for x, y in points:
            counts['points'] += 1
            if x % 4 != 2 or y % 2 != 1 or x//2 < 3**2*5*7**2*11:
                continue
            n, a = x//2, (y+1)//2
            p = primes.first(n, 2046)
            if p is None or n % (p*p):
                continue
            t, e = strip_power(n, p)
            q = primes.first(t, q_bound)
            if q is None or t % (q*q) == 0:
                continue
            power, ap = prime_power(p, e)
            b = ap*((q+1)//2)
            if a % b:
                continue
            f, h = (4*power*q)**2, k*b*b
            if f >= h:
                continue
            r_bound = (f + isqrt(f*h))//(h-f)
            if r_bound < q+2:
                continue
            counts['prefixes'] += 1
            r = primes.first(t//q, min(trial_cap, r_bound))
            if r is None:
                if r_bound > trial_cap:
                    counts['unresolved_r'] += 1
                continue
            s, exponent = strip_power(t//q, r)
            if not q < r < s or exponent < 2 or s % 2 == 0:
                continue
            if b*prime_power(r, exponent)[1]*((s+1)//2) == a:
                counts['survivors'] += 1
                print(f'Integer reconstruction: K={k}, p={p}, e={e}, q={q}, '
                      f'r={r}, f={exponent}, s={s:#x}', flush=True)
    return counts


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, default=1024)
    parser.add_argument('--trial-cap', type=int, default=2**21)
    parser.add_argument('--cross-check', action='store_true')
    parser.add_argument('--first-k', type=int, default=5)
    parser.add_argument('--stop-k', type=int, default=456)
    parser.add_argument('--orbit-seeds', action='store_true')
    parser.add_argument('--quotient-table', help='use only quotient values in this prefix table')
    parser.add_argument('--check-bounds', action='store_true')
    parser.add_argument('--radical-free', action='store_true')
    args = parser.parse_args()
    if not 1 <= args.bits <= 45953 or not 3 <= args.trial_cap <= 10**7:
        parser.error('Expected 1..45953 bits and a prime trial cap of at most 10^7')
    quotient_stop = 1058 if args.orbit_seeds else 456
    if not 5 <= args.first_k < args.stop_k <= quotient_stop:
        parser.error(f'Expected a nonempty quotient interval contained in [5, {quotient_stop})')
    if args.check_bounds:
        print(exact_bounds(args.radical_free))
    elif args.orbit_seeds:
        eligible = None
        if args.quotient_table:
            with open(args.quotient_table) as rows:
                eligible = {int(row.split()[0]) for row in rows}
        orbit_seeds(args.first_k, args.stop_k, eligible)
    else:
        result = scan(args.bits, args.trial_cap, args.cross_check, args.first_k, args.stop_k)
        for key, value in sorted(result.items()):
            print(f'{key} = {value}')
