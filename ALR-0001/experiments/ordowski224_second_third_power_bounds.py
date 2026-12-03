"""Exact bounds for p*q^e*r^f*s with p<q<r<s and both exponents at least two."""
import argparse
from bisect import bisect_right
from math import gcd, isqrt, prod

from ordowski224 import passes_discriminant, prime_sieve
from ordowski224_first_third_power import third_prime_bound


def first_prime_cells():
    for p in prime_sieve(513)[1]:
        a = (p+1)//2
        F = (8*p)**2
        for k in range(5, 289):
            H = k*a*a
            if isqrt(k)**2 == k or H <= F or not passes_discriminant(p, 1, k):
                continue
            if H*((p+2)*(p+4))**2 >= F*((p+3)*(p+5))**2:
                continue
            upper = (4*H-1)//(H-F)-1
            if upper >= p+2:
                yield p, a, k, upper


def bound_cells(radical_free=False):
    rows = list(first_prime_cells())
    primes = prime_sieve(max(row[3] for row in rows)+1)[1]
    for p, a, k, q_cap in rows:
        for q in primes[bisect_right(primes, p):bisect_right(primes, q_cap)]:
            if not passes_discriminant(q, 2, k):
                continue
            F, H = (8*p*(q+1))**2, k*(a*q)**2
            upper, lower = F*(q+3)**2, H*(q+2)**2
            if upper <= lower:
                continue
            for parity, correction in ((2, q+2), (3, 2*q+1)):
                power = q**(parity+1)
                while upper*power**2 <= lower*(power+correction)**2:
                    power *= q*q
                f, g = F, H
                if F == H:
                    raise ArithmeticError("A nonsquare quotient has a rational square root")
                if F > H:
                    if F*power**2 >= H*(power+correction)**2:
                        continue
                    while F*(power*q*q)**2 < H*(power*q*q+correction)**2:
                        power *= q*q
                    f, g = F*power**2, H*(power+correction)**2
                r = third_prime_bound(f, g, radical_free)
                if r >= q+2:
                    yield p, q, r, 8*p*(q+1)*(r+1)


def independent_prefix_replay():
    """Replay the full height by orbit traversal and direct prime-product divisibility."""
    from ordowski224_pell_independent import positive_points
    from sympy import primerange

    first_primes = list(map(int, primerange(3, 513)))
    second_primes = list(map(int, primerange(3, 44382)))
    first_product, second_product = prod(first_primes), prod(second_primes)
    quotients = points = prefixes = 0
    for k in range(5, 289):
        if isqrt(k)**2 == k:
            continue
        quotients += 1
        orbit = positive_points(k, (1 << 8021)-1)
        points += len(orbit)
        for x, y in orbit:
            if x % 4 != 2 or y % 2 == 0 or x//2 < 3*5**2*7**2*11:
                continue
            n, count = x//2, (y+1)//2
            known_first = gcd(n, first_product)
            if known_first == 1:
                continue
            p = next(prime for prime in first_primes if known_first % prime == 0)
            if n % (p*p) == 0 or count % ((p+1)//2):
                continue
            rest = n//p
            known_second = gcd(rest, second_product)
            if known_second == 1:
                continue
            q = next(prime for prime in second_primes if known_second % prime == 0)
            if rest % (q*q):
                continue
            power, q_count, term = 1, 1, 1
            e = 0
            while rest % q == 0:
                rest //= q
                e += 1
                power *= q
            for _ in range(e-1, -1, -2):
                q_count += power//(q*term) * ((q-1)//2)
                term *= q*q
            b = ((p+1)//2)*q_count
            F, H = (4*p*power)**2, k*b*b
            if count % b == 0 and F < H and H*(q+2)**2 < F*(q+3)**2:
                prefixes += 1
                print(f"Unresolved Python prefix K={k}, p={p}, q={q}, e={e}")
    print(quotients, points, prefixes)
    if prefixes:
        raise ArithmeticError("Independent prefix replay retained candidates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--radical-free', action='store_true')
    parser.add_argument('--independent-prefix-replay', action='store_true')
    args = parser.parse_args()
    if args.independent_prefix_replay:
        independent_prefix_replay()
        return
    rows = list(bound_cells(args.radical_free))
    bounds = tuple(max(row[i] for row in rows) for i in range(4))
    if any(value >= 2**bits for value, bits in zip(bounds, (9,16,26,50))):
        raise ArithmeticError("A claimed upper bound was exceeded")
    print(len(rows), *bounds)


if __name__ == '__main__':
    main()
