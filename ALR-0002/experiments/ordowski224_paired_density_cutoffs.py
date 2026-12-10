"""Compute exact examples for the sufficient paired-density cutoff."""

from math import isqrt


def cutoff(factors, pairs, gap):
    scale = 4**factors + 1
    linear = 2 * (factors - 2*pairs) * scale
    constant = (2*pairs*(gap + 2) + 4) * scale
    floor = (linear + isqrt(linear**2 + 4*constant)) // 2
    candidate = floor + (floor**2 < linear*floor + constant)

    def passes(bound):
        return bound**2 >= linear*bound + constant

    assert passes(candidate) and not passes(candidate - 1)

    # Cross-check by integer bisection without a square root.
    low = linear
    high = candidate + 1
    assert not passes(low) and passes(high)
    while high - low > 1:
        middle = (low + high) // 2
        if passes(middle):
            high = middle
        else:
            low = middle
    assert high == candidate
    return candidate


if __name__ == "__main__":
    print("factors\tpairs\tmax_gap\tpaired_cutoff\tunconditional_cutoff")
    for r, m, gap in ((5, 2, 2), (5, 2, 20), (6, 3, 2), (6, 3, 20), (10, 5, 20)):
        print(r, m, gap, cutoff(r, m, gap), 2*r*(4**r + 1), sep="\t")
