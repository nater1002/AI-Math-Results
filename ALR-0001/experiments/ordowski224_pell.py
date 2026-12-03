"""Exact bounded Pell search for either interior repeated prime in A000224."""

import argparse
from collections import Counter
from functools import cache
from math import gcd, isqrt, prod

from ordowski224 import prime_sieve


def pell_points(k, limit):
    """Emit each positive solution with y <= limit, including nonprimitive points."""
    root = isqrt(k)
    if k <= 4 or root * root == k:
        raise ValueError("Expected a nonsquare k > 4")
    m, den, digit = 0, 1, root
    old_p, old_q, p, q = 1, 0, root, 1
    while q <= limit:
        m = den * digit - m
        den = (k - m * m) // den
        digit = (root + m) // den
        next_p, next_q = digit * p + old_p, digit * q + old_q
        norm = p*p - k*q*q
        mixed = p*old_p - k*q*old_q
        if abs(p*old_q - q*old_p) != 1 or next_q < q:
            raise ArithmeticError("Invalid convergent basis")
        # If x^2-k*y^2=4-k and q<=y<next_q, the second coordinate in
        # this unimodular basis has |b|*p <= |norm|*next_q + (k-4)*q.
        band_end = min(limit, next_q - 1)
        if q <= band_end:
            bound = (abs(norm)*band_end + (k-4)*q) // p
            for b in range(-bound, bound + 1):
                disc = k*b*b + norm*(4-k)
                if disc < 0:
                    continue
                d = isqrt(disc)
                if d*d != disc:
                    continue
                for signed in ((d, -d) if d else (0,)):
                    a, remainder = divmod(signed - mixed*b, norm)
                    if remainder:
                        continue
                    x, y = a*p + b*old_p, a*q + b*old_q
                    if x > 0 and q <= y <= band_end:
                        if x*x - k*y*y != 4-k:
                            raise ArithmeticError("Invalid Pell point")
                        yield x, y
        old_p, old_q, p, q = p, q, next_p, next_q


class PrimeBlock:
    """Find the least prime divisor in a bounded sorted list by product bisection."""

    def __init__(self, primes):
        self.minimum, self.maximum = primes[0], primes[-1]
        if len(primes) <= 32:
            self.primes = primes
            self.product = prod(primes)
        else:
            mid = len(primes) // 2
            self.left, self.right = PrimeBlock(primes[:mid]), PrimeBlock(primes[mid:])
            self.product = self.left.product * self.right.product

    def first(self, n, cap):
        if self.minimum > cap:
            return None
        if self.maximum <= cap and gcd(n, self.product) == 1:
            return None
        if hasattr(self, 'primes'):
            return next((p for p in self.primes if p <= cap and n % p == 0), None)
        return self.left.first(n, cap) or self.right.first(n, cap)


@cache
def prefix_limit(p, k):
    f, h = (8*p)**2, k*((p+1)//2)**2
    return (min(f, h) + isqrt(f*h)) // abs(f-h)


def second(n, count, p, q):
    u = n // p
    power = 1
    exponent = 0
    while u % q == 0:
        power *= q
        u //= q
        exponent += 1
    correction = q+2 if exponent % 2 == 0 else 2*q+1
    prefix_count = (p+1)//2 * ((q*power+correction)//(2*(q+1)))
    four_count, rem = divmod(4*count, prefix_count)
    if rem:
        return None
    total = four_count-u-1
    delta = total*total-4*u
    if total <= 0 or delta < 0:
        return None
    d = isqrt(delta)
    if d*d == delta and (total-d) % 2 == 0:
        r, s = (total-d)//2, (total+d)//2
        if q < r < s and r*s == u:
            return (p, q, exponent, r, s)
    return None


def third(n, count, p, q, r_cap):
    t = n//(p*q)
    four_count, rem = divmod(4*count, ((p+1)//2)*((q+1)//2))
    if rem:
        return None
    # K < [L(1+1/r)]^2 and L^2 < K yield this exact cap.
    # The caller has already checked those two quotient inequalities where needed.
    for e in range(2, 26):
        if (q+2)**(e+1) >= t:
            break
        def sign(r):
            power = r**e
            c = r+2 if e % 2 == 0 else 2*r+1
            return (t+power)*(r*power+c) - four_count*power*(r+1)
        lo, hi = q+2, min(r_cap, 1 << ((t.bit_length()+e)//(e+1)))
        if lo > hi or sign(lo) > 0 or sign(hi) < 0:
            continue
        while lo < hi:
            mid = (lo+hi)//2
            if sign(mid) < 0:
                lo = mid+1
            else:
                hi = mid
        if sign(lo) == 0 and t % (lo**e) == 0 and t//lo**e > lo:
            return (p, q, lo, e, t//lo**e)
    return None


@cache
def third_cap(p, q, k):
    f, h = (4*p*q)**2, k*(((p+1)//2)*((q+1)//2))**2
    if f >= h:
        return 0
    return (f+isqrt(f*h))//(h-f)


def exceptional_corner():
    # Necessary divisor condition for the single exception to the prefix bound.
    target = 525**2 - 1
    divisors = {d for u in range(1, isqrt(target)+1) if target % u == 0
                for d in (u, target//u)}
    total = 0
    for d in divisors:
        s = 2*d-1
        if s > 7:
            total += 1
            a = 88*d
            if ((525*s)**2-1) % (a*(a-1)) == 0:
                raise ArithmeticError(f"Exceptional candidate s={s}")
    return total


def orbit_points(k, limit):
    """Independent comparison using LMM representatives and the positive norm-one unit."""
    from sympy.solvers.diophantine.diophantine import diop_DN
    u, v = map(int, diop_DN(k, 1)[0])
    points = set()
    for xi, yi in diop_DN(k, 4-k):
        for x in {int(xi), -int(xi)}:
            y = abs(int(yi))
            # Move to the first point with strictly positive x in this orbit.
            while x <= 0:
                x, y = u*x+k*v*y, v*x+u*y
            while u*x-k*v*y > 0:
                x, y = u*x-k*v*y, u*y-v*x
            while y <= limit:
                points.add((x,y))
                x, y = u*x+k*v*y, v*x+u*y
    return points


def run(first_k, stop_k, bits, cross, endpoints=False):
    quotients = [k for k in range(first_k, stop_k) if isqrt(k)**2 != k]
    max_q = max((prefix_limit(p,k) for k in quotients for p in range(3, 2047, 2)), default=0)
    if max_q >= 2**19:
        raise ArithmeticError("Global second-prime bound failed")
    primes = PrimeBlock(prime_sieve(max(max_q+1, 2048))[1])
    stats = Counter()
    if endpoints:
        from ordowski224_pell_cross import second_possible, third_possible
    stats['corner_checks'] = exceptional_corner()
    limit = (1 << bits)-1
    for k in quotients:
        stats['quotients'] += 1
        candidates = pell_points(k, limit)
        if cross:
            candidates = list(candidates)
            other = orbit_points(k, limit)
            if set(candidates) != other or len(candidates) != len(other):
                raise ArithmeticError(f"Pell orbit mismatch for k={k}")
        for x, y in candidates:
            stats['pell_points'] += 1
            if x % 4 != 2 or y % 2 != 1:
                continue
            n, count = x//2, (y+1)//2
            if n < 3*5**2*7*11:
                continue
            p = primes.first(n, 2046)
            if p is None or n % (p*p) == 0:
                continue
            q = primes.first(n//p, prefix_limit(p, k))
            if q is None:
                continue
            if n % (q*q) == 0:
                stats['second_prefixes'] += 1
                hit = second(n, count, p, q)
                if endpoints and second_possible(n, count, p, q):
                    raise ArithmeticError(f'Alternate second-position candidate at k={k}')
            else:
                if p >= 1023 or third_cap(p, q, k) <= q:
                    continue
                stats['third_prefixes'] += 1
                hit = third(n, count, p, q, third_cap(p, q, k))
                if endpoints and third_possible(n, count, p, q):
                    stats['third_modular_inconclusive'] += 1
            if hit:
                raise ArithmeticError(f"Check candidate k={k}, n={n}, factors={hit}")
    return stats


def self_check():
    for k in range(5, 256):
        if isqrt(k)**2 == k:
            continue
        expected = set()
        for y in range(1, 2049):
            value = k*y*y+4-k
            x = isqrt(value)
            if x*x == value:
                expected.add((x,y))
        got = list(pell_points(k,2048))
        if len(got) != len(expected) or set(got) != expected:
            raise ArithmeticError(f"Direct Pell check failed at {k}")
    for e in range(2, 26):
        p, q, r, s = 3, 5, 7, 17
        for rep in [q,r]:
            n = p*q*r*s*rep**(e-1)
            prime_count = len({x*x % (rep**e) for x in range(rep**e)}) if e <= 4 else (
                1 + (rep-1)//2*sum(rep**j for j in range(e-1,-1,-2)))
            count = prod((t+1)//2 for t in (p,q,r,s) if t != rep)*prime_count
            got = second(n,count,p,q) if rep == q else third(n,count,p,q,37)
            if got != ((p,q,e,r,s) if rep == q else (p,q,r,e,s)):
                raise ArithmeticError("Positive factor reconstruction control failed")
    print("All nonsquare quotients agree with direct search through y=2048.")


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--self-check', action='store_true')
    ap.add_argument('--cross-check', action='store_true')
    ap.add_argument('--check-endpoints', action='store_true')
    ap.add_argument('--first-k', type=int, default=5)
    ap.add_argument('--stop-k', type=int, default=256)
    ap.add_argument('--bits', type=int, default=7400)
    args = ap.parse_args()
    if args.self_check:
        self_check()
    else:
        if not (5 <= args.first_k < args.stop_k <= 256 and 1 <= args.bits <= 8192):
            ap.error("Expected a subinterval of [5,256) and 1..8192 bits")
        print(dict(sorted(run(args.first_k, args.stop_k, args.bits, args.cross_check, args.check_endpoints).items())))
        print("integer_survivors = 0")
