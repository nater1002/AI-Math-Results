"""Two exact interval checks for the upper end of the quotient-1822 branch."""

from bisect import bisect_right
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, prod

from sympy import primerange

from ordowski224_five_with_three import center, endpoint_by_cross_products, envelopes


K = 1822
MIN_PRIME = 9200
MAX_FIRST = 9371
MAX_LAST = 9897
TAIL = 32
CENTER_LIMIT = Fraction(16384, 9)
DISCRIMINANT = K*(K-4)


def closed_ratio_squared(p, e):
    correction = p+2 if e % 2 == 0 else 2*p+1
    return Fraction((p+1)*p**e, p**(e+1)+correction)**2


def fraction_route():
    primes = [p for p in primerange(MIN_PRIME, MAX_LAST)
              if pow(DISCRIMINANT, (p-1)//2, p) == 1]
    # Index 0 is e=2, index 1 is e=3, index 2 is e=4, index 3 is the limit.
    factors = {p: [closed_ratio_squared(p, e) for e in (2, 3, 4)] + [Fraction(p+1, p)**2]
               for p in primes}
    centers = [center(a) for a in range(9, TAIL+1)]
    count_floor = {p: K*(1-Fraction(81, p**8)) for p in primes}
    prime_rows = set()
    survivors = []

    def possible_pattern(row, lower, upper):
        if CENTER_LIMIT*upper <= count_floor[row[0]]:
            return False
        index = min(bisect_right(centers, count_floor[row[0]]/upper), len(centers)-1)
        return centers[index]*lower < K

    for row in combinations(primes, 4):
        if row[0] >= MAX_FIRST:
            break
        top = prod(factors[p][3] for p in row)
        if CENTER_LIMIT*top <= count_floor[row[0]]:
            continue
        prime_rows.add(row)
        for coarse in product((0, 1), repeat=4):
            low = prod(factors[p][e] for p, e in zip(row, coarse))
            high = prod(factors[p][3 if e else 0] for p, e in zip(row, coarse))
            if not possible_pattern(row, low, high):
                continue
            for exps in product(*((1, 2) if e else (0,) for e in coarse)):
                low = prod(factors[p][e] for p, e in zip(row, exps))
                high = prod(factors[p][3 if e == 2 else e] for p, e in zip(row, exps))
                if possible_pattern(row, low, high):
                    survivors.append((row, exps))
    return primes, prime_rows, sorted(survivors)


def compare(left, right):
    return left[0]*right[1] < right[0]*left[1]


def pair_product(values):
    numerator, denominator = 1, 1
    for a, b in values:
        numerator *= a
        denominator *= b
    return numerator, denominator


def sliced_square_count(p, e):
    return 1 + (p-1)//2 * sum(p**(e-1-2*j) for j in range((e+1)//2))


def cross_product_route():
    primes = [p for p in range(MIN_PRIME | 1, MAX_LAST, 2)
              if all(p % d for d in range(3, isqrt(p)+1, 2))
              and any(x*x % p == DISCRIMINANT % p for x in range(1, (p+1)//2))]
    centers = [((16*3**a)**2, sliced_square_count(3, a)**2) for a in range(9, TAIL+1)]
    ceiling = (16384, 9)
    cap = {p: ((p+1)**2, p**2) for p in primes}
    factors = {p: [(p**(2*e), (2*sliced_square_count(p, e))**2) for e in (2, 3, 4)]
               for p in primes}
    prime_rows = set()
    survivors = []
    for row in combinations(primes, 4):
        first = row[0]
        if first >= MAX_FIRST:
            break
        floor = K*(first**8-81), first**8
        if not compare(floor, pair_product([ceiling, *(cap[p] for p in row)])):
            continue
        prime_rows.add(row)
        for exps in product((0, 1, 2), repeat=4):
            low = pair_product(factors[p][e] for p, e in zip(row, exps))
            high = pair_product(cap[p] if e == 2 else factors[p][e] for p, e in zip(row, exps))
            if not compare(floor, pair_product((ceiling, high))):
                continue
            for a, anchor in enumerate(centers, 9):
                if not compare(pair_product((anchor, low)), (K, 1)):
                    break
                upper = ceiling if a == TAIL else anchor
                if compare(floor, pair_product((upper, high))):
                    survivors.append((row, exps))
                    break
    return primes, prime_rows, survivors


def verify_reduction():
    p = MIN_PRIME
    endpoints = ((571, 580), (1291, 1300), (1534, 1552), (1741, 1750),
                 (1777, 1795), (1804, 1822), (1813, 1831))
    lo, hi = envelopes(p)
    for a, (left, right) in enumerate(endpoints, 1):
        top = center(a) if a < 7 else CENTER_LIMIT
        assert left <= center(a)*lo and top <= right*hi
        assert endpoint_by_cross_products(p, a, left, right, tail=a == 7)
    pairs = [(a, k) for a, (lo, hi) in enumerate(endpoints, 1)
             for k in range(lo+1, hi) if k % 9 == 4]
    assert pairs == [(3, 1543), (5, 1786), (6, 1813), (7, 1822)]
    for a in (7, 8):
        assert center(a) <= K*hi
        assert endpoint_by_cross_products(p, a, 0, K)
    assert CENTER_LIMIT <= K*(1-Fraction(6, p)-Fraction(4, p**2))
    prime_upper = prod(Fraction(t+1, t)**2 for t in (p, p+2, p+4, MAX_LAST))
    assert CENTER_LIMIT*prime_upper <= K*(1-Fraction(4, p**2))


def main():
    verify_reduction()
    first, second = fraction_route(), cross_product_route()
    assert first == second
    primes, rows, survivors = first
    assert (len(primes), len(rows), len(survivors)) == (43, 6113, 0)
    print(f'{len(primes)} admissible primes, {len(rows):,} surviving prime tuples at the asymptotic bound')
    print('Zero survivors after all exponent cases in both exact routes.')


if __name__ == '__main__':
    main()
