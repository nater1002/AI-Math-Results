"""Exact height bounds for p^e*q^f*r*s with ordered primes and e,f >= 2."""

import argparse
from bisect import bisect_right
from collections import Counter
from math import gcd, isqrt, prod

from ordowski224 import passes_discriminant, prime_sieve
from ordowski224_first_third_power import third_prime_bound


def least_eligible(p, start, c, F, H):
    """First p^(e+1) in this parity with F*p^(2e+2) > H*(p^(e+1)+c)^2."""
    h = p**(start+1)
    while F*h*h <= H*(h+c)**2:
        h *= p*p
    return h


def second_prime_cells(radical_free):
    for p in prime_sieve(2047)[1]:
        F = (16*(p+1))**2
        for k in range(5, 656):
            if isqrt(k)**2 == k or not passes_discriminant(p, 2, k):
                continue
            if k*(p+1)**8 <= 256*p**8:
                continue
            H = k*p*p
            if F == H:
                raise ArithmeticError("A nonsquare quotient has a rational square root")
            if F < H:
                cap = third_prime_bound(F, H, radical_free)
            else:
                cap = 0
                for start, c in ((2, p+2), (3, 2*p+1)):
                    h = least_eligible(p, start, c, F, H)
                    u, g = F*h*h, H*(h+c)**2
                    cap = max(cap, (4*u-1)//(u-g)-1)
                    if h > p**(start+1):
                        j = h//(p*p)
                        cap = max(cap, third_prime_bound(F*j*j, H*(j+c)**2, radical_free))
            if cap >= p+2:
                yield p, k, cap


def third_prime_cap(p, q, k, stats=None):
    """Bound r by separating the two exponents at a common cutoff."""
    F, H = (16*(p+1)*(q+1))**2, k*(p*q)**2
    if F <= H:
        return 0
    c, d = 2*p+1, 2*q+1
    C = c+d+1
    z = max(c*d, (4*C*F+F-H-1)//(F-H))
    upper, lower = F*z*z, H*(z+C)**2
    if upper <= lower:
        raise ArithmeticError("Joint tail failed the strict quotient window")
    cap = (4*upper-1)//(upper-lower)-1

    # If either power is below z, keep it exact and start the other at its
    # smallest power that satisfies the strict upper quotient window.
    for small, large in ((p, q), (q, p)):
        for e, correction in ((2, small+2), (3, 2*small+1)):
            h = small**(e+1)
            while h < z:
                f, g = F*h*h, H*(h+correction)**2
                if f > g:
                    for f_start, other in ((2, large+2), (3, 2*large+1)):
                        j = least_eligible(large, f_start, other, f, g)
                        a, b = f*j*j, g*(j+other)**2
                        cap = max(cap, (4*a-1)//(a-b)-1)
                        if stats is not None:
                            stats['fixed-power cells'] += 1
                h *= small*small
    return cap


def compute(radical_free, only_q=False):
    rows = list(second_prime_cells(radical_free))
    max_q = max(row[2] for row in rows)
    print(f'first cells = {len(rows)}, maximum q cap = {max_q}', flush=True)
    if only_q:
        return
    primes = prime_sieve(max_q+1)[1]
    result = [0,0,0,0]
    stats = Counter()
    for p, k, stop in rows:
        lo, hi = bisect_right(primes, p), bisect_right(primes, stop)
        for q in primes[lo:hi]:
            if not passes_discriminant(q, 2, k):
                continue
            r = third_prime_cap(p, q, k, stats)
            if r >= q+2:
                stats['prefix cells'] += 1
                N = 16*(p+1)*(q+1)*(r+1)
                result = [max(a,b) for a,b in zip(result,(p,q,r,N))]
    for key, value in sorted(stats.items()):
        print(f'{key} = {value}')
    if any(value >= 2**bits for value,bits in zip(result,(10,20,41,70))) or result[1] > 600217:
        raise ArithmeticError("A claimed bound was exceeded")
    print(*result)


def square_unit_count(p, power):
    terms = 0
    term = power//p
    while term:
        terms += term
        term //= p*p
    return 1 + ((p-1)//2)*terms


def independent_replay(first, stop):
    """Recheck the prefix test with another prime sieve and square-unit counts."""
    from sympy import primerange
    from ordowski224_pell_independent import positive_points

    small = list(map(int, primerange(3, 2047)))
    large = list(map(int, primerange(3, 600218)))
    small_product, large_product = prod(small), prod(large)
    counts = Counter(quotients=0, points=0, prefixes=0)
    for k in range(first, stop):
        if isqrt(k)**2 == k:
            continue
        counts['quotients'] += 1
        points = positive_points(k, (1 << 10853)-1)
        counts['points'] += len(points)
        for x, y in points:
            if x % 4 != 2 or y % 2 == 0 or x//2 < 3**2*5**2*7*11:
                continue
            n, count = x//2, (y+1)//2
            small_factors = gcd(n, small_product)
            if small_factors == 1:
                continue
            p = next(r for r in small if small_factors % r == 0)
            if n % (p*p):
                continue
            core = n
            while core % p == 0:
                core //= p
            ap = square_unit_count(p, n//core)
            if count % ap:
                continue
            large_factors = gcd(core, large_product)
            if large_factors == 1:
                continue
            q = next(r for r in large if large_factors % r == 0)
            if q <= p or core % (q*q):
                continue
            remainder = core
            while remainder % q == 0:
                remainder //= q
            aq = square_unit_count(q, core//remainder)
            b = ap*aq
            F, H = (4*(n//remainder))**2, k*b*b
            if count % b == 0 and H < F and F*((q+2)*(q+4))**2 < H*((q+3)*(q+5))**2:
                counts['prefixes'] += 1
                print(f'Unresolved prefix K={k}, p={p}, q={q}, y bits={y.bit_length()}')
    for key in ('quotients', 'points', 'prefixes'):
        print(f'{key} = {counts[key]}')
    if counts['prefixes']:
        raise ArithmeticError("Independent prefix replay retained candidates")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--radical-free', action='store_true')
    parser.add_argument('--q-only', action='store_true')
    parser.add_argument('--independent-prefix-replay', action='store_true')
    parser.add_argument('--first-k', type=int, default=5)
    parser.add_argument('--stop-k', type=int, default=656)
    args = parser.parse_args()
    if not 5 <= args.first_k < args.stop_k <= 656:
        parser.error('Expected a nonempty interval contained in [5, 656)')
    if args.independent_prefix_replay:
        independent_replay(args.first_k, args.stop_k)
    else:
        compute(args.radical_free, args.q_only)
