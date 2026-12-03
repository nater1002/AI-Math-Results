"""Exact prefix and exponent bounds for n = p*q*r^e*s, e >= 2."""

import argparse
from bisect import bisect_left
from collections import Counter
from math import gcd, isqrt

from ordowski224 import first_true, passes_discriminant, prime_sieve
from ordowski224_largest_power import QUOTIENTS
from ordowski224_squarefree4_independent import odd_primes_below, possible_mod_prime_square


def cells():
    """Generate all (p, q, K, start, stop) cells with start <= r < stop."""
    _, first_primes = prime_sieve(1023)
    prefixes = []
    for p in first_primes:
        a = (p + 1) // 2
        f = (8 * p)**2
        for k in QUOTIENTS:
            h = k * a**2
            if h >= f or not passes_discriminant(p, 1, k):
                continue
            q_stop = (h + isqrt(f * h)) // (f - h) + 1
            if q_stop > p + 2:
                prefixes.append((p, a, k, q_stop))
    _, second_primes = prime_sieve(max(row[3] for row in prefixes))
    for p, a, k, q_stop in prefixes:
        for index in range(bisect_left(second_primes, p + 2), bisect_left(second_primes, q_stop)):
            q = second_primes[index]
            b = a * ((q + 1) // 2)
            if gcd(p * q, b) != 1 or not passes_discriminant(q, 1, k):
                continue
            f, h = (4 * p * q)**2, k * b**2
            if f >= h:
                continue
            r_stop = (f + isqrt(f * h)) // (h - f) + 1
            if r_stop > q + 2:
                yield p, q, k, q + 2, r_stop


def bisection_endpoint(start, excludes):
    stop = start
    while not excludes(stop):
        stop *= 2
    return first_true(start, stop, excludes)


def cells_by_bisection():
    """Recompute cell endpoints directly from the two increasing ratio inequalities."""
    prefixes = []
    for p in odd_primes_below(1023):
        a = (p + 1) // 2
        for k in QUOTIENTS:
            f, h = (8 * p)**2, k * a**2
            if h >= f or not possible_mod_prime_square(p, k):
                continue
            q_stop = bisection_endpoint(p + 2, lambda q: f * q**2 >= h * (q + 1)**2)
            if q_stop > p + 2:
                prefixes.append((p, a, k, q_stop))
    second_primes = odd_primes_below(max(row[3] for row in prefixes))
    for p, a, k, q_stop in prefixes:
        for index in range(bisect_left(second_primes, p + 2), bisect_left(second_primes, q_stop)):
            q = second_primes[index]
            b = a * ((q + 1) // 2)
            if gcd(p * q, b) != 1 or not possible_mod_prime_square(q, k):
                continue
            f, h = (4 * p * q)**2, k * b**2
            if f >= h:
                continue
            r_stop = bisection_endpoint(q + 2, lambda r: f * (r + 1)**2 <= h * r**2)
            if r_stop > q + 2:
                yield p, q, k, q + 2, r_stop


def exponent_tail_excluded(b, r, k, num, den, t, power):
    """Test the two adjacent last-base endpoints using h = r^(e+1)."""
    lower = num * (t + 1) * power
    lower_den = den * (t + 2) * (power + 2 * r + 1)
    if lower**2 < k * lower_den**2:
        return False
    count_num = b * power
    upper = num * (t * count_num + 2 * (r + 1))
    upper_den = den * (t + 1) * count_num
    return upper**2 <= k * upper_den**2


def integer_last_base(core, b, k, r):
    """Return an odd integer solution s > r, including composites."""
    lead = 4 * core**2 - k * b**2
    if lead <= 0:
        return None
    linear = 2 * k * b * (b - 1)
    constant = 4 + k * b * (b - 2)
    disc = linear**2 + 4 * lead * constant
    root = isqrt(disc)
    if root**2 == disc:
        s, rem = divmod(linear + root, 2 * lead)
        if rem == 0 and s >= r + 2 and s % 2:
            return s
    return None


def scan(cell_list, prime_start, prime_stop):
    """Close every exponent in the selected cells and third-prime interval."""
    _, primes = prime_sieve(prime_stop)
    stats = Counter()
    for p, q, k, start, stop in cell_list:
        m, b = p * q, ((p + 1) // 2) * ((q + 1) // 2)
        for index in range(bisect_left(primes, max(start, prime_start)), bisect_left(primes, stop)):
            r = primes[index]
            stats['third_prime_entries'] += 1
            if b % r == 0 or not passes_discriminant(r, 2, k):
                continue
            stats['entries_after_modular_filters'] += 1
            num, den = 4 * m * (r + 1), b * r
            f, h = num**2, k * den**2
            t = (h + isqrt(f * h)) // (f - h)
            power, v = r**3, 2 * (r + 1)
            # The uniform power bound in the research note excludes every e >= 26.
            for e in range(2, 27):
                if exponent_tail_excluded(b, r, k, num, den, t, power):
                    stats['largest_tail_start'] = max(stats['largest_tail_start'], e)
                    break
                c = 2 * r + 1 if e % 2 else r + 2
                a, rem = divmod(power + c, v)
                if rem:
                    raise ArithmeticError(f'Nonintegral square count for {r}^{e}')
                stats['exponents_before_tail'] += 1
                core_count = b * a
                if gcd(core_count, m * r) == 1:
                    stats['quadratics'] += 1
                    core = m * (power // r)
                    s = integer_last_base(core, core_count, k, r)
                    if s is not None:
                        n, total = core * s, core_count * ((s + 1) // 2)
                        if n**2 - 1 != k * total * (total - 1):
                            raise ArithmeticError('Quadratic root failed the original equation')
                        raise ArithmeticError(f'Integer survivor: {(p, q, r, e, s, k)}')
                power *= r
            else:
                raise ArithmeticError(f'Exponent bound failed for {(p, q, r, k)}')
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cross-check-cells', action='store_true', help='Compare the complete cell generators')
    parser.add_argument('--prime-start', type=int, default=3, help='Verify r at or above this endpoint')
    parser.add_argument('--prime-stop', type=int, help='Verify r below this exclusive endpoint')
    parser.add_argument('--cells', nargs=2, type=int, metavar=('START', 'STOP'),
                        help='Use a half-open shard of the stable zero-based cell order')
    args = parser.parse_args()
    all_cells = list(cells())
    maximum = max(cell[4] for cell in all_cells)
    print(f'cells = {len(all_cells)}')
    print(f'interval_length_sum = {sum(stop - start for _, _, _, start, stop in all_cells)}')
    print(f'largest_second_prime = {max(cell[1] for cell in all_cells)}')
    print(f'third_prime_cutoff = {maximum}')
    if args.cross_check_cells:
        if all_cells != list(cells_by_bisection()):
            raise ArithmeticError('The independent cell generator disagrees')
        print('independent_cells_match = yes')
    if args.prime_stop is None:
        if args.cells is not None or args.prime_start != 3:
            parser.error('--cells and --prime-start require --prime-stop')
        return
    if not 3 <= args.prime_start < args.prime_stop <= maximum:
        parser.error(f'Require 3 <= prime-start < prime-stop <= {maximum}')
    start, stop = args.cells or (0, len(all_cells))
    if not 0 <= start < stop <= len(all_cells):
        parser.error('Invalid half-open cell shard')
    print(f'checked_domain: cells [{start}, {stop}), r in [{args.prime_start}, {args.prime_stop})',
          flush=True)
    for name, value in sorted(scan(all_cells[start:stop], args.prime_start, args.prime_stop).items()):
        print(f'{name} = {value}')
    print('integer_survivors = 0')


if __name__ == '__main__':
    main()
