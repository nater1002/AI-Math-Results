"""Cross-check the quotient-1822 prime-factor sieve over an exact interval."""

import argparse
from fractions import Fraction
from math import gcd

from sympy import factorint, primerange

from ordowski224_five_with_three import center, endpoint_by_cross_products, envelopes
from ordowski224_quotient1786_orbits import multiply, unit_power, verify_seeds
from ordowski224_quotient1822 import K, UNIT, cycle
from ordowski224_quotient1822_upper import sliced_square_count


ANCHOR_MODULUS = 3**7
ANCHOR_PERIOD = 486


def by_cycles(seed, phases, prime):
    period, zero_phases = cycle(seed, prime, lambda x, y: x == 0)
    common = gcd(ANCHOR_PERIOD, period)
    return bool({j % common for j in phases} & {j % common for j in zero_phases})


def by_powers(seed, phases, prime):
    # The norm-one unit modulo prime has order dividing prime minus the
    # Legendre symbol. Factor this bound to find the orbit-square step order.
    bound = prime - (1 if pow(K, (prime-1)//2, prime) == 1 else -1)
    step = unit_power(K, UNIT, 2*ANCHOR_PERIOD, prime)
    assert unit_power(K, step, bound, prime) == (1, 0)
    order = bound
    for factor in map(int, factorint(bound)):
        while order % factor == 0 and unit_power(K, step, order//factor, prime) == (1, 0):
            order //= factor
    assert unit_power(K, step, order, prime) == (1, 0)
    target = (pow(K-4, order, prime), 0)
    for phase in phases:
        point = multiply(K, seed, unit_power(K, UNIT, phase, prime), prime)
        if unit_power(K, point, 2*order, prime) == target:
            return True
    return False


def compare(start, stop):
    rows = []
    for seed in sorted(verify_seeds(K, UNIT)):
        if not cycle(seed, 3, lambda x, y: x == 0)[1]:
            continue
        period, phases = cycle(seed, ANCHOR_MODULUS, lambda x, y: x == 0)
        assert period == ANCHOR_PERIOD and phases
        rows.append((seed, phases))
    assert len(rows) == 2
    check_count4561(rows)
    eligible, excluded = [], []
    for prime in map(int, primerange(start, stop)):
        if pow(K*(K-4), (prime-1)//2, prime) != 1:
            continue
        direct = [by_cycles(seed, phases, prime) for seed, phases in rows]
        powered = [by_powers(seed, phases, prime) for seed, phases in rows]
        assert direct == powered, (prime, direct, powered)
        (eligible if any(direct) else excluded).append(prime)
    print(f'[{start}, {stop}): {len(eligible) + len(excluded)} split primes, '
          f'{len(eligible)} compatible with both tests.')
    print(f'Excluded: {excluded}')
    print(f'Retained: {eligible}')
    if start <= 4657 and 4721 < stop:
        assert [p for p in eligible if 4657 <= p <= 4721] == [4657, 4673, 4721]
        pair_cap = Fraction(16384, 9*K) * (1+Fraction(1, 4657))**2 * (1+Fraction(1, 4721))**2
        assert pair_cap <= 1-Fraction(4, 4657**2)
        p, q = 4657, 4673
        for a in (12, 13):
            cap = center(a)/K * (1+Fraction(1, p))**2 * (1+Fraction(1, q))**2
            sliced = Fraction((16*3**a*(p+1)*(q+1))**2, K*(sliced_square_count(3, a)*p*q)**2)
            assert cap == sliced and (cap <= 1) == (a == 12)
        print('At p = 4657, exactly two repeats require q = 4673 and a >= 13.')


def check_quotient_endpoints():
    endpoints = ((571, 580), (1291, 1300), (1534, 1552), (1741, 1759),
                 (1777, 1795), (1804, 1822), (1813, 1831))
    for p in (4075, 4076):
        lo, hi = envelopes(p)
        decisions = []
        for a, (left, right) in enumerate(endpoints, 1):
            top = Fraction(16384, 9) if a == 7 else center(a)
            ok = left <= center(a)*lo and top <= right*hi
            assert ok == endpoint_by_cross_products(p, a, left, right, tail=a == 7)
            decisions.append(ok)
        assert all(decisions) == (p == 4076)
    assert center(7) <= K*envelopes(4076)[1]
    assert endpoint_by_cross_products(4076, 7, 0, K)
    print('Quotient grid and anchor-exponent boundary agree at 4,076.')


def check_count4561(rows):
    for seed, _ in rows:
        period, phases = cycle(seed, 27, lambda x, y: x == 0)
        count_period, count_phases = cycle(seed, 9122, lambda x, y: y == 9121)
        assert (period, count_period) == (6, 2280)
        assert not ({j % 6 for j in phases} & {j % 6 for j in count_phases})
        for j in count_phases:
            first = multiply(K, seed, unit_power(K, UNIT, j, 9122), 9122)
            assert first[1] == 9121
    p = 4657
    assert sliced_square_count(p, 2) == (p*p-p+2)//2 == 2377*4561
    print('The count divisor 4561 excludes quotient 1822 at exact exponent two of 4657.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('start', type=int)
    parser.add_argument('stop', type=int)
    args = parser.parse_args()
    if not 911 < args.start < args.stop <= 100_000:
        parser.error('use 911 < start < stop <= 100000 for the complete cycle comparison')
    check_quotient_endpoints()
    compare(args.start, args.stop)
