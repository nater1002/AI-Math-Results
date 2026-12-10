"""Reproduce the four complete positive-orbit obstructions and the prime cutoff."""

from fractions import Fraction
from math import isqrt

from sympy.solvers.diophantine.diophantine import diop_DN

from ordowski224_five_with_three import center, envelopes, endpoint_by_cross_products, first_passing
from ordowski224_pell_band_certificate import denominator_bands


def multiply(k, first, second, modulus=None):
    x, y = first
    u, v = second
    point = (u*x + k*v*y, v*x + u*y)
    if modulus is None:
        return point
    return tuple(coordinate % modulus for coordinate in point)


def is_seed(k, unit, x, y):
    u, v = unit
    return x > 0 and y > 0 and x*x - k*y*y == 4-k and u*x - k*v*y <= 0


def band_seeds(k, unit, bands):
    found = set()
    for p, q, previous_p, previous_q, stop, radius in bands:
        norm = p*p - k*q*q
        cross = p*previous_p - k*q*previous_q
        assert abs(p*previous_q - q*previous_p) == 1
        assert abs(norm)*(stop-1) + (k-4)*q < p*(radius+1)
        for c in range(-radius, radius+1):
            discriminant = k*c*c + norm*(4-k)
            if discriminant < 0:
                continue
            root = isqrt(discriminant)
            if root*root != discriminant:
                continue
            for w in {root, -root}:
                a, remainder = divmod(w-c*cross, norm)
                x, y = a*p + c*previous_p, a*q + c*previous_q
                if remainder == 0 and q <= y < stop and is_seed(k, unit, x, y):
                    found.add((x, y))
    return found


def lmm_seeds(k, unit):
    found = set()
    inverse = unit[0], -unit[1]
    for x, y in diop_DN(k, 4-k):
        for signed_x in {int(x), -int(x)}:
            point = signed_x, abs(int(y))
            while point[0] <= 0:
                point = multiply(k, point, unit)
            while (previous := multiply(k, point, inverse))[0] > 0:
                point = previous
            assert is_seed(k, unit, *point)
            found.add(point)
    return found


def unit_power(k, unit, exponent, modulus):
    result = (1, 0)
    while exponent:
        if exponent % 2:
            result = multiply(k, result, unit, modulus)
        unit = multiply(k, unit, unit, modulus)
        exponent //= 2
    return result


def check_cycles(k, unit, seeds, modulus, period, excludes):
    period_unit = unit_power(k, unit, period, modulus)
    shortest_periods = []
    for seed in sorted(seeds):
        start = tuple(coordinate % modulus for coordinate in seed)
        assert multiply(k, seed, period_unit, modulus) == start
        point = start
        for i in range(period):
            assert excludes(*point)
            point = multiply(k, point, unit, modulus)
            if point == start:
                shortest_periods.append(i+1)
                break
        assert point == start
    return sorted(shortest_periods)


def verify_seeds(k, unit):
    u, v = unit
    assert u*u - k*v*v == 1
    assert tuple(diop_DN(k, 1)[0]) == unit
    bands = list(denominator_bands(k, u))
    assert bands[0][1] == 1 and bands[-1][4] == u
    assert all(first[4] == second[1] for first, second in zip(bands, bands[1:]))
    seeds = band_seeds(k, unit, bands)
    assert seeds == lmm_seeds(k, unit)
    print(f'{k}: {len(bands)} bands, {sum(2*row[-1]+1 for row in bands):,} coefficient tests, {len(seeds)} seeds')
    return seeds


def verify_cutoff():
    endpoints = ((571, 580), (1291, 1300), (1534, 1552), (1741, 1750),
                 (1777, 1795), (1804, 1822), (1813, 1822))

    def rational_check(p):
        lower, upper = envelopes(p)
        return all(
            lo <= center(a)*lower and (center(a) if a < 7 else Fraction(16384, 9)) <= hi*upper
            for a, (lo, hi) in enumerate(endpoints, 1)
        )

    def cross_check(p):
        return all(
            endpoint_by_cross_products(p, a, lo, hi, tail=(a == 7))
            for a, (lo, hi) in enumerate(endpoints, 1)
        )

    assert first_passing(rational_check) == first_passing(cross_check) == 9371
    residual = [(a, k) for a, (lo, hi) in enumerate(endpoints, 1)
                for k in range(lo+1, hi) if k % 9 == 4]
    assert residual == [(3, 1543), (5, 1786), (6, 1813)]
    print(f'Cutoff 9,371, exact exponent-quotient pairs {residual}')


def main():
    cases = (
        (1543, (6643215129085261568619128, 169120149360850062054141), 10, 22, 2,
         lambda x, y: y != 21),
        (1750, (251, 6), 2, 62, 15, lambda x, y: y != 61),
        (1786, (78064935471648262925, 1847205775499723178), 10, 36, 6,
         lambda x, y: x % 9 != 0 or y % 4 != 3),
        (1813, (1555849, 36540), 4, 9, 1, lambda x, y: x != 0),
    )
    for k, unit, expected_seeds, modulus, period, excludes in cases:
        seeds = verify_seeds(k, unit)
        assert len(seeds) == expected_seeds
        periods = check_cycles(k, unit, seeds, modulus, period, excludes)
        assert len(periods) == expected_seeds
        print(f'  Complete cycles modulo {modulus}: {periods}')
    verify_cutoff()


if __name__ == '__main__':
    main()
