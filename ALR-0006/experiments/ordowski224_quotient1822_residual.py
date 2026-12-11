"""Check the last-prime window receipts at unrounded rational precision."""

import argparse
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path

from ordowski224_quotient1822_upper import sliced_square_count


K = 1822
SCALE = 1 << 60
ANCHOR_TAIL = 40
MAX_SPLITS = 24


square_count = lru_cache(maxsize=8192)(sliced_square_count)


@lru_cache(maxsize=8192)
def count_ratio_squared(prime, exponent):
    return Fraction(prime**exponent, 2*square_count(prime, exponent))**2


@lru_cache(maxsize=8192)
def ratio_limit(prime):
    return Fraction(prime+1, prime)**2


def normalised_intervals(primes, tags):
    """A positive tag is exact. A negative one includes every exponent at least its absolute value."""
    result = []
    for prime, tag in zip(primes, tags):
        lo = count_ratio_squared(prime, abs(tag))
        hi = ratio_limit(prime) if tag < 0 else lo
        result.append((lo, hi))
    return result


def product_interval(intervals):
    # The full product has five local ratios. Preserve its normalisation
    # when only the four prefix factors are present.
    return tuple(Fraction(4**5, K)*prod(bounds) for bounds in zip(*intervals))


def split(tags, intervals):
    index = max((i for i, tag in enumerate(tags) if tag < 0),
                key=lambda i: intervals[i][1]-intervals[i][0])
    yield tags[:index] + (-tags[index],) + tags[index+1:]
    yield tags[:index] + (tags[index]-1,) + tags[index+1:]


def direct_equation(primes, tags):
    n = prod(p**e for p, e in zip(primes, tags))
    a = prod(square_count(p, e) for p, e in zip(primes, tags))
    return n*n-1 == K*a*(a-1)


def fixed_last(primes, initial):
    pending = [(initial, 0)]
    while pending:
        tags, depth = pending.pop()
        intervals = normalised_intervals(primes, tags)
        lo, hi = product_interval(intervals)
        count_min = prod(square_count(p, abs(e)) for p, e in zip(primes, tags))
        if lo >= 1 or hi <= 1-Fraction(1, count_min):
            continue
        if all(tag > 0 for tag in tags):
            if direct_equation(primes, tags):
                raise ArithmeticError(f'Equation candidate with primes {primes} and exponents {tags}')
        elif depth == MAX_SPLITS:
            raise ArithmeticError(f'Unresolved exponent interval {primes} {tags}')
        else:
            pending.extend((cover, depth+1) for cover in split(tags, intervals))


def floor(value):
    return value.numerator // value.denominator


def ceil(value):
    return -floor(-value)


def last_window(lo, hi, third, first_power):
    if first_power:
        if hi <= 1:
            return 0, 0
        lower = 2*(hi-Fraction(1, SCALE))/(hi-1)-2
        upper = 2*lo/(lo-1) if lo > 1 else None
    else:
        if lo >= 1:
            return 0, 0
        lower = 2*lo/(1-lo)-2
        upper = 2*hi/(1-hi)+2 if hi < 1 else None
    return max(third+1, floor(lower)+1), ceil(upper) if upper is not None else None


def square_residues(p):
    return {x*x % p for x in range(1, (p+1)//2)}


AT_101, AT_911 = square_residues(101), square_residues(911)


def last_prime_necessary(s):
    return s % 2 == 1 and (s % 101 in AT_101) == ((s % 911 in AT_911) != (s % 4 == 3))


def first_power_exact_root(primes, exponents):
    m = prod(p**e for p, e in zip(primes, exponents))
    c = prod(square_count(p, e) for p, e in zip(primes, exponents))
    lead = 4*m*m-K*c*c
    if lead <= 0:
        return
    linear = 2*K*c*(c-1)
    constant = K*c*(c-2)+4
    disc = linear*linear+4*lead*constant
    root = isqrt(disc)
    if root*root == disc and (linear+root) % (2*lead) == 0:
        s = (linear+root)//(2*lead)
        if s > primes[-1] and last_prime_necessary(s):
            raise ArithmeticError(f'First-power quadratic candidate {primes} {exponents} {s}')


def unknown_last(primes, initial, first_power):
    pending = [(initial, 0)]
    while pending:
        tags, depth = pending.pop()
        intervals = normalised_intervals(primes, tags)
        # In the four-factor prefix the last local ratio has yet to be included.
        lo, hi = product_interval(intervals)
        lo_s, hi_s = last_window(lo, hi, primes[-1], first_power)
        if hi_s is not None and hi_s-lo_s <= 256:
            for s in range(lo_s|1, hi_s, 2):
                if last_prime_necessary(s):
                    fixed_last(primes+(s,), tags+((1 if first_power else -2),))
        elif first_power and all(tag > 0 for tag in tags):
            first_power_exact_root(primes, tags)
        elif depth == MAX_SPLITS or all(tag > 0 for tag in tags):
            raise ArithmeticError(f'Unresolved prime interval {primes} {tags} {lo_s} {hi_s}')
        else:
            pending.extend((cover, depth+1) for cover in split(tags, intervals))


def verify(paths, span, fixed_pair=False):
    points, windows = set(), set()
    covered = {'inverse': [], 'ordered': []}
    for path in paths:
        pending_counts = {'point': 0, 'wide': 0}
        complete = False
        first_primes = set()
        for line in path.read_text().splitlines():
            name, *fields = line.split('\t')
            if complete:
                raise ValueError(f'Data after completion marker in {path}')
            if name == 'done':
                if tuple(map(int, fields[-2:])) != (pending_counts['wide'], pending_counts['point']):
                    raise ValueError(f'Incomplete receipt {path}')
                start, stop = map(int, fields[:2])
                if not all(start <= p < stop for p in first_primes):
                    raise ValueError(f'Candidate outside completed range in {path}')
                route = path.name.split('-', 1)[0]
                if route in covered:
                    covered[route].append((start, stop))
                complete = True
                continue
            a, p, b, q, c, r, d, first, lower, upper = map(int, fields)
            repeats = (2, 3, 4, -5)
            if fixed_pair:
                valid_prefix = (p, q) == (4657, 4673) and a not in (13, 14) and c in repeats and (
                    (b == 1 and d in repeats and first == 0) or
                    (b in (3, 4, -5) and d in (1, *repeats)))
            else:
                valid_prefix = all(tag in repeats for tag in (b, c, d))
            if not (valid_prefix and 3 < p < q < r and 8 <= a <= ANCHOR_TAIL and first in (0, 1)):
                raise ValueError(f'Invalid candidate in {path}: {line}')
            first_primes.add(p)
            primes, exponents = (3, p, q, r), (-a if a == ANCHOR_TAIL else a, b, c, d)
            if name == 'point' and r < lower and upper == lower+1:
                points.add((primes+(lower,), exponents+((1 if first else -2),)))
            elif name == 'wide':
                windows.add((primes, exponents, bool(first)))
            else:
                raise ValueError(f'Unrecognised interval record from {path}: {line}')
            pending_counts[name] += 1
        if not complete:
            raise ValueError(f'Missing completion marker in {path}')
    if span:
        for route, ranges in covered.items():
            endpoint = span[0]
            for left, right in sorted(ranges):
                if left != endpoint or right <= left:
                    raise ValueError(f'Noncontiguous {route} ranges')
                endpoint = right
            if endpoint != span[1]:
                raise ValueError(f'Missing {route} ranges')
    for primes, tags in sorted(points):
        fixed_last(primes, tags)
    for primes, tags, first in sorted(windows):
        unknown_last(primes, tags, first)
    print(f'Checked {len(points)} fixed last-prime cells and {len(windows)} wider cells exactly. Zero survivors.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipts', nargs='+', type=Path)
    parser.add_argument('--span', nargs=2, type=int, metavar=('START', 'STOP'),
                        help='require both search routes to cover the entire half-open range')
    parser.add_argument('--fixed-pair', action='store_true', help='check the exceptional (4657,4673) prefix')
    args = parser.parse_args()
    verify(args.receipts, args.span, args.fixed_pair)
