"""Generate finite (p, q, K, start, stop) cells for n = p*q*r*s^e, e >= 2."""

import argparse
from collections import Counter
from itertools import takewhile
from math import gcd, isqrt
import sys

from ordowski224 import first_true, passes_discriminant, prime_sieve
from ordowski224_squarefree4_independent import odd_primes_below, possible_mod_prime_square

# K < 256 and n >= 3*5*7*11^2. The square-quotient bound excludes every square K > 4.
QUOTIENTS = tuple(k for k in range(5, 256) if isqrt(k)**2 != k)


def cutoff(m, b, remaining, k):
    """A Bernoulli upper cutoff for the next of `remaining` first powers."""
    scaled = (2**(remaining + 1) * m)**2
    gap = scaled - k * b**2
    if gap <= 0:
        return None
    return (2 * remaining * scaled + gap - 1) // gap - 1


def cells_by_formula():
    p_stop = max(cutoff(1, 1, 3, k) for k in QUOTIENTS)
    _, primes = prime_sieve(p_stop)
    rows = []
    for p in primes:
        a = (p + 1) // 2
        for k in QUOTIENTS:
            q_stop = cutoff(p, a, 2, k)
            if q_stop is not None and q_stop > p + 2 and passes_discriminant(p, 1, k):
                rows.append((p, a, k, q_stop))
    q_stop_max = max(row[3] for row in rows)
    if q_stop_max > 2**18:
        raise ArithmeticError('Middle-prime bound exceeds verifier input range')
    _, primes = prime_sieve(q_stop_max)
    for p, a, k, q_stop in rows:
        for q in takewhile(lambda candidate: candidate < q_stop, primes):
            if q <= p or not passes_discriminant(q, 1, k):
                continue
            m, b = p * q, a * ((q + 1) // 2)
            if gcd(m, b) != 1:
                continue
            leading, lower = (4 * m)**2, k * b**2
            if lower >= leading:
                continue
            r_stop = (lower + isqrt(leading * lower)) // (leading - lower) + 1
            if q + 2 < r_stop:
                yield p, q, k, q + 2, r_stop


def bisection_cutoff(m, b, minimum, remaining, k):
    """Invert the full lower bound with distinct-odd lower limits."""
    def excludes(lower):
        numerator = 2 * m
        denominator = b
        for index in range(remaining):
            p = lower + 2 * index
            numerator *= 2 * p
            denominator *= p + 1
        return numerator**2 >= k * denominator**2

    upper = minimum
    while not excludes(upper):
        upper *= 2
        if upper > 2**64:
            raise ArithmeticError('No verified endpoint in the alternate generator')
    return first_true(minimum, upper, excludes)


def cells_by_bisection():
    """Generate cells using trial-division primes and no closed-form cutoffs."""
    p_stop = bisection_cutoff(1, 1, 3, 3, max(QUOTIENTS))
    rows = []
    for p in odd_primes_below(p_stop):
        a = (p + 1) // 2
        for k in QUOTIENTS:
            if k * a**2 >= (8 * p)**2 or not possible_mod_prime_square(p, k):
                continue
            q_stop = bisection_cutoff(p, a, p + 2, 2, k)
            if q_stop > p + 2:
                rows.append((p, a, k, q_stop))
    q_stop_max = max(row[3] for row in rows)
    if q_stop_max > 2**18:
        raise ArithmeticError('Middle-prime bound exceeds verifier input range')
    primes = odd_primes_below(q_stop_max)
    for p, a, k, q_stop in rows:
        for q in takewhile(lambda candidate: candidate < q_stop, primes):
            if q <= p or not possible_mod_prime_square(q, k):
                continue
            m, b = p * q, a * ((q + 1) // 2)
            if gcd(m, b) != 1 or k * b**2 >= (4 * m)**2:
                continue
            r_stop = bisection_cutoff(m, b, q + 2, 1, k)
            if q + 2 < r_stop:
                yield p, q, k, q + 2, r_stop


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cross-check', action='store_true', help='Use bisection and trial division')
    args = parser.parse_args()
    counts = Counter()
    generator = cells_by_bisection if args.cross_check else cells_by_formula
    for p, q, k, start, stop in generator():
        counts['cells'] += 1
        counts['interval_length_sum'] += stop - start
        counts['third_prime_cutoff'] = max(counts['third_prime_cutoff'], stop)
        counts['largest_first_prime_in_cells'] = max(counts['largest_first_prime_in_cells'], p)
        counts['largest_second_prime_in_cells'] = max(counts['largest_second_prime_in_cells'], q)
        print(p, q, k, start, stop)
    if not counts:
        raise ArithmeticError('No generated cells')
    for name, value in sorted(counts.items()):
        print(f'{name} = {value}', file=sys.stderr)


if __name__ == '__main__':
    main()
