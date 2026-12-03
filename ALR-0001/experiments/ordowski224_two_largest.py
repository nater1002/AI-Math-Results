"""Check n=p*q*r^e*s^f, e,f >= 2, in the proved quotient and height bounds."""

import argparse
from collections import Counter
from math import gcd, isqrt

from ordowski224 import prime_power, prime_sieve
from ordowski224_pell import PrimeBlock, orbit_points, pell_points, prefix_limit


def last_factor(power, count, r):
    """Recover the last base from the count formula in either exponent parity."""
    for parity, linear, constant in ((0, 1, 2), (1, 2, 1)):
        denominator = power + linear - 2*count
        if denominator <= 0:
            continue
        s, rem = divmod(2*count-constant, denominator)
        if rem or s <= r or s % 2 == 0:
            continue
        rest, f = power, 0
        while rest % s == 0:
            rest //= s
            f += 1
        if rest == 1 and f >= 2 and f % 2 == parity:
            yield s, f


def alternate_last_factor(power, count, r):
    from sympy import perfect_power

    root = perfect_power(power, big=True, factor=False)
    if root is not False:
        s, f = map(int, root)
        if s > r and s % 2 == 1:
            actual = 1 + (s-1)//2 * sum(s**j for j in range(f-1, -1, -2))
            if actual == count:
                yield s, f


def scan(bits, first_k, stop_k, use_orbits, trial_cap):
    primes = PrimeBlock(prime_sieve(max(2**19-1, trial_cap)+1)[1])
    counts = Counter(prefixes=0, square_cofactors=0, unresolved_r=0,
                     terminal_checks=0, integer_survivors=0)
    enumerate_points = orbit_points if use_orbits else pell_points
    terminal = alternate_last_factor if use_orbits else last_factor
    for k in range(first_k, stop_k):
        if isqrt(k)**2 == k:
            continue
        counts['quotients'] += 1
        for x, y in enumerate_points(k, (1 << bits)-1):
            counts['pell_points'] += 1
            if x % 4 != 2 or y % 2 != 1:
                continue
            n, a = x//2, (y+1)//2
            if n < 3*5*7**2*11**2:
                continue
            p = primes.first(n, 1022)
            if p is None or n % (p*p) == 0:
                continue
            q = primes.first(n//p, min(2**19-1, prefix_limit(p, k)))
            if q is None or n % (q*q) == 0:
                continue
            b = ((p+1)//2)*((q+1)//2)
            f, h = (4*p*q)**2, k*b*b
            if f >= h or a % b:
                continue
            # Strict Bernoulli cutoff on r+1. If the first eligible odd r is
            # already too large, every ordered prime pair is impossible.
            upper = (4*h-1)//(h-f)-1
            if upper < q+2:
                continue
            counts['prefixes'] += 1
            cofactor = n//(p*q)
            if isqrt(cofactor)**2 == cofactor:
                counts['square_cofactors'] += 1
            counts['largest_inclusive_third_prime_bound'] = max(
                counts['largest_inclusive_third_prime_bound'], upper)
            r = primes.first(cofactor, min(upper, trial_cap))
            if r is None:
                if upper > trial_cap:
                    counts['unresolved_r'] += 1
                continue
            if r <= q or cofactor % (r*r):
                continue
            e = 0
            while cofactor % r == 0:
                cofactor //= r
                e += 1
            count, rem = divmod(a//b, prime_power(r, e)[1])
            if rem or count <= 1 or cofactor <= r:
                continue
            counts['terminal_checks'] += 1
            for s, f in terminal(cofactor, count, r):
                counts['integer_survivors'] += 1
                print(f'Survivor K={k}, p={p}, q={q}, r={r}, e={e}, s={s:#x}, f={f}')
    return counts


def scan_relaxed(bits, first_k, stop_k, trial_cap):
    from sympy import primerange
    from ordowski224_pell_independent import eligible_prefixes, positive_points

    primes = list(map(int, primerange(3, 2**19)))
    third_primes = list(map(int, primerange(7, trial_cap+1)))
    counts = Counter(prefixes=0, repeated_third=0, unresolved=0)
    for k in range(first_k, stop_k):
        if isqrt(k)**2 == k:
            continue
        rows = [(p, qs, product) for p, qs, product in eligible_prefixes(k, primes) if p < 1023]
        points = positive_points(k, (1 << bits)-1)
        counts['pell_points'] += len(points)
        for x, y in points:
            if x % 4 != 2 or y % 2 != 1 or x//2 < 3*5*7**2*11**2:
                continue
            n, a = x//2, (y+1)//2
            for p, qs, q_product in rows:
                if n % p or n % (p*p) == 0:
                    continue
                core = n//p
                q_divisors = gcd(core, q_product)
                if q_divisors == 1:
                    continue
                for q in qs:
                    if q_divisors % q or core % (q*q) == 0:
                        continue
                    b = (p+1)*(q+1)//4
                    f, h = (4*p*q)**2, k*b*b
                    if h <= f or a % b or f*(q+3)**4 <= h*(q+2)**4:
                        continue
                    counts['prefixes'] += 1
                    r_stop = (4*h-1)//(h-f)
                    if r_stop-1 > trial_cap:
                        counts['unresolved'] += 1
                        continue
                    t = core//q
                    for r in third_primes:
                        if r >= r_stop:
                            break
                        if r > q and t % (r*r) == 0:
                            counts['repeated_third'] += 1
                            remaining, e = t, 0
                            while remaining % r == 0:
                                remaining //= r
                                e += 1
                            ar = 1 + (r-1)//2 * sum(r**j for j in range(e-1, -1, -2))
                            count, rem = divmod(a//b, ar)
                            if not rem and count > 1 and remaining > r:
                                counts['unresolved'] += 1
    return counts


def self_check():
    for s in (11, 17, 101):
        for f in range(2, 12):
            power, count = prime_power(s, f)
            for recover in (last_factor, alternate_last_factor):
                if list(recover(power, count, 7)) != [(s, f)]:
                    raise ArithmeticError(f'Positive control failed at s={s}, f={f}')
    print('Both terminal methods recovered the positive controls for each parity.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, default=9470)
    parser.add_argument('--first-k', type=int, default=5)
    parser.add_argument('--stop-k', type=int, default=256)
    parser.add_argument('--orbits', action='store_true')
    parser.add_argument('--relaxed-prefixes', action='store_true')
    parser.add_argument('--trial-cap', type=int, default=4096)
    parser.add_argument('--self-check', action='store_true')
    args = parser.parse_args()
    if args.self_check:
        self_check()
        raise SystemExit(0)
    if not 1 <= args.bits <= 9470:
        parser.error('Expected 1..9470 bits')
    if not 5 <= args.first_k < args.stop_k <= 256 or args.trial_cap < 3:
        parser.error('Expected a nonempty subinterval of [5,256) and trial cap >= 3')
    if args.relaxed_prefixes:
        counts = scan_relaxed(args.bits, args.first_k, args.stop_k, args.trial_cap)
    else:
        counts = scan(args.bits, args.first_k, args.stop_k, args.orbits, args.trial_cap)
    for key, value in sorted(counts.items()):
        print(f'{key} = {value}')
