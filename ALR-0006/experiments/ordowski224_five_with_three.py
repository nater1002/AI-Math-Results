"""Exact boundary calculations for the five-prime branch anchored at 3."""

from fractions import Fraction


ANCHOR_BINS = ((571, 580), (1291, 1300), (1534, 1543), (1741, 1750),
               (1777, 1795), (1804, 1813), (1813, 1822))


def center(exponent):
    correction = 7 if exponent % 2 else 5
    return Fraction(128 * 3**exponent, 3**(exponent + 1) + correction)**2


def envelopes(prime):
    lower = 1 - Fraction(8, prime)
    upper_denominator = lower - Fraction(4, prime**2)
    return lower, upper_denominator


def check_reduction(prime):
    lower, denominator = envelopes(prime)
    for index, (left, right) in enumerate(ANCHOR_BINS, 1):
        minimum = center(index)
        maximum = center(index) if index < 7 else Fraction(16384, 9)
        if not (left <= minimum * lower and maximum <= right * denominator):
            return False
    return True


def endpoint_by_cross_products(prime, exponent, left, right, tail=False):
    a = (16 * 3**exponent)**2
    # Independent formula for A(3^e): add disjoint unit-valuation slices.
    b = (1 + sum(3**(exponent - 1 - 2*j) for j in range((exponent + 1)//2)))**2
    high_num, high_den = (16384, 9) if tail else (a, b)
    return (left * b * prime <= a * (prime - 8)
            and high_num * prime**2 <= right * high_den * (prime**2 - 8*prime - 4))


def first_passing(test):
    lower, upper = 128, 1_000_000
    assert not test(lower) and test(upper)
    while upper - lower > 1:
        middle = (upper + lower)//2
        if test(middle):
            upper = middle
        else:
            lower = middle
    return upper


def main():
    reduction = first_passing(check_reduction)
    exclusion = first_passing(lambda p: center(5) <= 1786 * envelopes(p)[1])
    reduction_cross = first_passing(lambda p: all(
        endpoint_by_cross_products(p, j, *bounds, tail=(j == 7))
        for j, bounds in enumerate(ANCHOR_BINS, 1)
    ))
    exclusion_cross = first_passing(lambda p: endpoint_by_cross_products(p, 5, 1777, 1786))
    assert (reduction, exclusion) == (reduction_cross, exclusion_cross) == (18908, 755836)
    for index, (left, right) in enumerate(ANCHOR_BINS, 1):
        residual = [k for k in range(left + 1, right) if k % 9 == 4]
        assert residual == ([1786] if index == 5 else [])
    print(f"reduction {reduction}, exclusion {exclusion}, sole intermediate exponent and quotient (5, 1786)")
    assert center(5) <= 1786 * (1 - Fraction(4, reduction**2))
    assert center(5) <= 1786 * (1 - Fraction(4*942 + 12, reduction**2))
    print("required repeated-factor prime cutoffs for one to four repeated factors")
    for j in range(1, 5):
        bound = first_passing(lambda p: center(5) <= 1786 * (1 - Fraction(2*j, p) - Fraction(4, p*p)))
        print(j, bound)


if __name__ == "__main__":
    main()
