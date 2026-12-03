"""Finite prefix bounds and exact sharded checks for n = p*q^e*r*s, e >= 2."""

import argparse
from bisect import bisect_left
from collections import Counter
from math import gcd, isqrt

from ordowski224 import first_true, passes_discriminant, prime_sieve
from ordowski224_largest_power import QUOTIENTS
from ordowski224_third_power import exponent_tail_excluded, integer_last_base


def second_prime_bounds():
    for p in prime_sieve(2047)[1]:
        a = (p + 1) // 2
        f = (8 * p)**2
        for k in QUOTIENTS:
            if k * (p + 1)**8 <= 256 * p**8 or not passes_discriminant(p, 1, k):
                continue
            h = k * a**2
            if h < f:
                s_stop = (h + isqrt(f * h)) // (f - h) + 1
                q_stop = s_stop - 4
            else:
                s_stop = None
                q_stop = (f + isqrt(f * h)) // (h - f) + 1
            if q_stop > p + 2:
                yield p, a, k, q_stop, s_stop


def parity_cutoff(q, start, correction, f, h, s_stop):
    """Use the least allowed exponent in this parity to bound the third prime."""
    cutoff = (correction * h + isqrt(correction**2 * f * h)) // (f - h)
    power = q**(start + 1)
    while power <= cutoff:
        power *= q**2
    upper, lower = f * power**2, h * (power + correction)**2
    gap = upper - lower
    if gap <= 0:
        raise ArithmeticError('Incorrect first exponent for the parity bound')
    bound = (4 * upper + gap - 1) // gap - 1
    if s_stop is not None:
        bound = min(bound, s_stop - 2)
    if bound <= q + 2:
        return q + 2

    def excludes(r):
        window_closed = upper * (r * (r + 2))**2 >= lower * ((r + 1) * (r + 3))**2
        return window_closed or (s_stop is not None and r >= s_stop - 2)

    return first_true(q + 2, bound, excludes)


def cells():
    """Yield every (p, q, K, exclusive third-prime cutoff) cell."""
    rows = list(second_prime_bounds())
    _, primes = prime_sieve(max(row[3] for row in rows))
    for p, a, k, q_stop, s_stop in rows:
        for index in range(bisect_left(primes, p + 2), bisect_left(primes, q_stop)):
            q = primes[index]
            if not passes_discriminant(q, 2, k):
                continue
            f, h = (8 * p * (q + 1))**2, k * (a * q)**2
            if f <= h:
                continue
            even = parity_cutoff(q, 2, q + 2, f, h, s_stop)
            odd = parity_cutoff(q, 3, 2 * q + 1, f, h, s_stop)
            r_stop = max(even, odd)
            if r_stop > q + 2:
                yield p, q, k, r_stop


def scan(cell_list, prime_start, prime_stop):
    _, primes = prime_sieve(prime_stop)
    counts = Counter()
    if prime_start <= 7 < prime_stop:
        # For the fixed corner, (s + 1)/2 must divide the square of the core minus one.
        core, core_count = 525, 88
        target = core**2 - 1
        divisors = {d for u in range(1, isqrt(target) + 1) if target % u == 0
                    for d in (u, target // u)}
        for d in sorted(divisors):
            s, count = 2 * d - 1, core_count * d
            if s <= 7:
                continue
            counts['exceptional_last_base_tests'] += 1
            if ((core * s)**2 - 1) % (count * (count - 1)) == 0:
                raise ArithmeticError(f'Odd integer survivor: {(3, 5, 2, 7, s)}')
    for p, q, k, stop in cell_list:
        first = bisect_left(primes, max(prime_start, q + 2))
        last = bisect_left(primes, stop)
        for index in range(first, last):
            r = primes[index]
            counts['third_prime_entries'] += 1
            m, b = p * r, (p + 1) * (r + 1) // 4
            if gcd(b, m * q) != 1 or not passes_discriminant(r, 1, k):
                continue
            num, den = 4 * m * (q + 1), b * q
            f, h = num**2, k * den**2
            if f <= h:
                continue
            t = (h + isqrt(f * h)) // (f - h)
            power, v = q**3, 2 * (q + 1)
            enough = max(3 * h * (t + 2)**2 * (2 * q + 1), f * (2 * t + 1) * v)
            for e in range(2, max(3, enough.bit_length()) + 1):
                if exponent_tail_excluded(b, q, k, num, den, t, power):
                    counts['latest_certified_tail_start'] = max(counts['latest_certified_tail_start'], e)
                    break
                correction = q + 2 if e % 2 == 0 else 2 * q + 1
                a, rem = divmod(power + correction, v)
                if rem:
                    raise ArithmeticError(f'Nonintegral square count for {q}^{e}')
                counts['exponents_before_tail'] += 1
                core, count = m * (power // q), b * a
                if gcd(core, count) == 1:
                    counts['terminal_quadratics'] += 1
                    s = integer_last_base(core, count, k, r)
                    if s is not None:
                        total = count * ((s + 1) // 2)
                        if (core * s)**2 - 1 != k * total * (total - 1):
                            raise ArithmeticError('Quadratic root failed the original equation')
                        raise ArithmeticError(f'Odd integer survivor: {(p, q, e, r, s, k)}')
                power *= q
            else:
                raise ArithmeticError(f'Exponent tail bound failed for {(p, q, r, k)}')
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prime-start', type=int, default=3)
    parser.add_argument('--prime-stop', type=int, help='Exclusive third-prime endpoint for a bounded check')
    args = parser.parse_args()
    cell_list = list(cells())
    maximum = max(row[3] for row in cell_list)
    print(f'cells = {len(cell_list)}')
    print(f'largest_second_prime = {max(row[1] for row in cell_list)}')
    print(f'third_prime_cutoff = {maximum}')
    print(f'interval_length_sum = {sum(stop - (q + 2) for _, q, _, stop in cell_list)}')
    if args.prime_stop is None:
        if args.prime_start != 3:
            parser.error('--prime-start requires --prime-stop')
        return
    if not 3 <= args.prime_start < args.prime_stop <= maximum:
        parser.error(f'Require 3 <= prime-start < prime-stop <= {maximum}')
    print(f'checked_domain: all cells, r in [{args.prime_start}, {args.prime_stop})', flush=True)
    for key, value in sorted(scan(cell_list, args.prime_start, args.prime_stop).items()):
        print(f'{key} = {value}')
    print('integer_survivors = 0')


if __name__ == '__main__':
    main()
