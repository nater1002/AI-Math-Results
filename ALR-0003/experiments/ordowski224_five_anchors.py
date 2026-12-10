"""Exact certificate cross-checks for three additional least-prime choices."""

from fractions import Fraction
from math import gcd

from ordowski224_five_with_three import envelopes, first_passing


ROWS = {
    5: [(707, 712), (1322, 1327), (1422, 1427), (1467, 1472), (1472, 1477)],
    7: [(780, 785), (1268, 1270), (1319, 1324), (1333, 1338)],
    11: [(857, 863), (1194, 1197), (1214, 1215), (1216, 1219)],
}


def centers(anchor, exponent, tail):
    power = anchor**exponent
    margin = 2*anchor + 1 if tail or exponent % 2 else anchor + 2
    low = Fraction(32*(anchor + 1)*power, anchor*power + margin)**2
    high = Fraction(32*(anchor + 1), anchor)**2 if tail else low
    return low, high


def check_bands(anchor, rows, second):
    lower_multiplier, upper_denominator = envelopes(second)
    for exponent, (left, right) in enumerate(rows, 1):
        low, high = centers(anchor, exponent, exponent == len(rows))
        if not (left <= low * lower_multiplier and high <= right * upper_denominator):
            return False
    return True


def main():
    for anchor, rows in ROWS.items():
        modulus = anchor**2
        allowed = {-pow(x*(x - 1), -1, modulus) % modulus
                   for x in range(modulus) if gcd(x*(x - 1), modulus) == 1}
        squares = {x*x % modulus for x in range(modulus)}
        alternate = {k for k in range(modulus) if gcd(k, modulus) == 1
                     and (k*(k - 4)) % modulus in squares}
        assert allowed == alternate
        for left, right in rows:
            assert all(k % modulus not in allowed for k in range(left + 1, right))
        threshold = first_passing(lambda p: check_bands(anchor, rows, p))
        assert threshold == {5: 33685, 7: 204894, 11: 55486}[anchor]
        print(anchor, len(allowed), len(rows), threshold, sep="\t")


if __name__ == "__main__":
    main()
