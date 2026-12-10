"""Resume the quotient-1822 branch with exact seed, period and witness checks."""

from fractions import Fraction
from math import gcd, prod

from sympy import primerange

from ordowski224_five_with_three import center, envelopes, endpoint_by_cross_products
from ordowski224_quotient1786_orbits import multiply, unit_power, verify_seeds
from ordowski224_quotient1822_upper import sliced_square_count


K = 1822
UNIT = (371368817235398339023103, 8700240303998557258992)


def cycle(seed, modulus, acceptable):
    start = point = tuple(x % modulus for x in seed)
    step = tuple(x % modulus for x in UNIT)
    indices = []
    for j in range(500_000):
        if acceptable(*point):
            indices.append(j)
        point = multiply(K, point, step, modulus)
        if point == start:
            return j+1, indices
    raise ArithmeticError(f'Cycle budget exceeded for modulus {modulus}')


def window():
    p = 6306
    rows = ((571, 580), (1291, 1300), (1534, 1552), (1741, 1750),
            (1777, 1795), (1804, 1822), (1813, 1831))
    lo, hi = envelopes(p)
    for a, (left, right) in enumerate(rows, 1):
        top = center(a) if a < 7 else Fraction(16384, 9)
        assert left <= center(a)*lo and top <= right*hi
        assert endpoint_by_cross_products(p, a, left, right, tail=a == 7)
    residual = [(a, k) for a, (left, right) in enumerate(rows, 1)
                for k in range(left+1, right) if k % 9 == 4]
    assert residual == [(3, 1543), (5, 1786), (6, 1813), (7, 1822)]
    for a in (7, 8):
        assert center(a) <= 1822*hi
        assert endpoint_by_cross_products(p, a, 0, 1822)
    print('Above the lower endpoint 6,306, the new quotient remaining is 1822 with a >= 9.')


def count23_obstruction(seeds):
    for seed in sorted(seeds):
        mod27_period, first = cycle(seed, 27, lambda x, y: x == 0)
        mod46_period, second = cycle(seed, 46, lambda x, y: y == 45)
        phase_modulus = gcd(mod27_period, mod46_period)
        assert not ({j % phase_modulus for j in first} & {j % phase_modulus for j in second})
    assert pow(3, 22, 184) == 1
    from_powers = [a for a in range(22) if (pow(3, a+1, 184) + (7 if a % 2 else 5)) % 184 == 0]
    from_slices = [a for a in range(22) if sliced_square_count(3, a) % 23 == 0]
    assert from_powers == from_slices == [5, 8]
    print('No exact quotient-1822 orbit passes 27 | x and y = -1 (mod 46).')
    print('The anchor count is divisible by 23 at exponents 5 and 8 modulo 22.')


def main():
    window()
    seeds = verify_seeds(K, UNIT)
    assert len(seeds) == 6
    count23_obstruction(seeds)
    at_three = sorted(seed for seed in seeds if cycle(seed, 3, lambda x, y: x == 0)[1])
    assert at_three == [(13108634082, 307102431), (25752054161807298, 603306064298049)]
    for seed in at_three:
        assert not cycle(seed, 64, lambda x, y: y == 63)[1]
        period, phases = cycle(seed, 2187, lambda x, y: x == 0)
        print(f'{seed}, 3^7 guard period {period}, eligible phases {phases}')
    assert pow(3, 64, 256) == 1
    residue_classes = [a for a in range(64)
                       if (pow(3, a+1, 256) + (7 if a % 2 else 5)) % 256 == 0]
    assert residue_classes == [10, 45]
    print(f'Excluded exponents modulo 64 by 32 dividing the count: {residue_classes}')

    for a in range(9, 13):
        selected = 0
        count = (3**(a+1) + (7 if a % 2 else 5))//8
        for seed in at_three:
            p, px = cycle(seed, 3**(a+1), lambda x, y: x % 3**a == 0 and x != 0)
            q, qy = cycle(seed, 2*count, lambda x, y: y == 2*count-1)
            d = gcd(p, q)
            selected += bool({j % d for j in px} & {j % d for j in qy})
        assert selected == (2 if a % 2 else 0)
        print(f'a = {a}: {selected} orbits compatible with the anchor count and exact exponent')

    seed = at_three[1]
    index = 3_528_509
    odd_primes = prod(primerange(5, 9371))
    modulus = 4 * (3**10) * (2*7382) * odd_primes
    x, y = multiply(K, seed, unit_power(K, UNIT, index, modulus), modulus)
    assert x % 4 == 2 and x % 3**9 == 0 and x % 3**10 != 0
    assert y % (2*7382) == 2*7382-1 and gcd(x, odd_primes) == 1
    print(f'Exact norm witness to the remaining arithmetic filters: {seed}, index {index:,}.')


if __name__ == '__main__':
    main()
