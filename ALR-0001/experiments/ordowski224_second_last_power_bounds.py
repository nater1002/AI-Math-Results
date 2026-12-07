"""Exact base bounds for p*q^e*r*s^f with ordered primes and e,f >= 2."""
import argparse
from bisect import bisect_right
from collections import Counter
from math import gcd, isqrt, prod

from ordowski224 import passes_discriminant, prime_sieve
from ordowski224_first_last_power_bounds import center_floor, largest_two_caps
from ordowski224_first_second_power_bounds import square_unit_count
from ordowski224_first_third_power import third_prime_bound


def first_cells(radical_free):
    for p in prime_sieve(2047)[1]:
        a = (p+1)//2
        F = (8*p)**2
        for k in range(5, 256):
            if isqrt(k)**2 == k or not passes_discriminant(p,1,k) or k*(p+1)**8 <= 256*p**8:
                continue
            H = k*a*a
            if F == H:
                raise ArithmeticError('Nonsquare quotient has a rational square root')
            cap = third_prime_bound(F, H, radical_free) if F < H else center_floor(F, H, radical_free)
            if cap >= p+2:
                yield p, k, cap


def cells(radical_free):
    rows = list(first_cells(radical_free))
    primes = prime_sieve(max(row[2] for row in rows)+1)[1]
    counts = Counter()
    for p, k, cap in rows:
        a = (p+1)//2
        for q in primes[bisect_right(primes, p):bisect_right(primes, cap)]:
            if not passes_discriminant(q, 2, k):
                continue
            F, H = (8*p*(q+1))**2, k*(a*q)**2
            if F <= H:
                continue
            for parity, c in ((2, q+2), (3, 2*q+1)):
                r_cap, s_cap, fixed = largest_two_caps(F, H, q, parity, c, q+2, radical_free)
                if r_cap < q+2:
                    continue
                counts['third-prime cells'] += 1
                counts['fixed powers'] += fixed
                if s_cap >= q+4:
                    yield p, q, r_cap, s_cap, 16*p*(q+1)*r_cap*(s_cap+1)
    for key, value in sorted(counts.items()):
        print(f'{key} = {value}')


def independent_prefix_replay():
    from sympy import nextprime, primerange
    from ordowski224_pell_independent import positive_points

    small_primes = list(map(int, primerange(3, 2047)))
    second_primes = list(map(int, primerange(3, 22194)))
    small_product, second_product = prod(small_primes), prod(second_primes)
    quotients = points = prefixes = unresolved = 0
    for k in range(5, 256):
        if isqrt(k)**2 == k:
            continue
        quotients += 1
        orbit = positive_points(k, (1<<1191)-1)
        points += len(orbit)
        for x, y in orbit:
            if x % 4 != 2 or y % 2 == 0 or x//2 < 3*5**2*7*11**2:
                continue
            n, count = x//2, (y+1)//2
            factors = gcd(n, small_product)
            if factors == 1:
                continue
            p = next(t for t in small_primes if factors % t == 0)
            if n % (p*p) == 0 or count % ((p+1)//2):
                continue
            core = n//p
            factors = gcd(core, second_product)
            if factors == 1:
                continue
            q = next(t for t in second_primes if factors % t == 0)
            if q <= p or core % (q*q):
                continue
            remainder = core
            while remainder % q == 0:
                remainder //= q
            power = core//remainder
            b = ((p+1)//2) * square_unit_count(q, power)
            F, H = (4*p*power)**2, k*b*b
            if count % b == 0 and H < F and F*(q+2)**2 < H*(q+3)**2:
                prefixes += 1
                r = int(nextprime(q))
                while F*r*r < H*(r+1)**2 and remainder % r:
                    r = int(nextprime(r))
                if F*r*r < H*(r+1)**2:
                    unresolved += 1
                    print(f'Unresolved prefix K={k}, p={p}, q={q}, r={r}')
                else:
                    print(f'No third-prime divisor K={k}, p={p}, q={q}, first prime beyond window={r}')
    print(quotients, points, prefixes, unresolved)
    if unresolved:
        raise ArithmeticError('Independent replay retained candidates')


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--radical-free', action='store_true')
    parser.add_argument('--independent-prefix-replay', action='store_true')
    args = parser.parse_args()
    if args.independent_prefix_replay:
        independent_prefix_replay()
    else:
        rows = list(cells(args.radical_free))
        maxima = tuple(max(row[i] for row in rows) for i in range(5))
        if maxima[1] > 22193 or any(value >= 2**exp for value, exp in zip(maxima, (9,15,29,58,113))):
            raise ArithmeticError('A claimed bound was exceeded')
        print('cells =',len(rows))
        print('maxima =',*maxima)
