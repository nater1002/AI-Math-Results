"""Cross-check a bounded third-prime domain without the early exponent stop."""

import argparse
from bisect import bisect_left

from ordowski224 import first_true
from ordowski224_squarefree4_independent import odd_primes_below
from ordowski224_third_power import cells_by_bisection


def search(prime_stop):
    primes = odd_primes_below(prime_stop)
    checks = 0
    for p, q, k, start, stop in cells_by_bisection():
        prefix_count = (p + 1) * (q + 1) // 4
        for index in range(bisect_left(primes, start), bisect_left(primes, stop)):
            r = primes[index]
            # Use all exponents allowed by the uniform bound, including both parities.
            for e in range(2, 26):
                power = r**e
                units = sum(r**(e - 2 * j - 1) for j in range((e + 1) // 2))
                core, b = p * q * power, prefix_count * (1 + (r - 1) * units // 2)
                if 4 * core**2 <= k * b**2:
                    continue

                def scaled_difference(s):
                    double_count = b * (s + 1)
                    return 4 * ((core * s)**2 - 1) - k * double_count * (double_count - 2)

                # With a positive leading coefficient the sign changes at one positive root.
                high = r + 2
                while scaled_difference(high) < 0:
                    high *= 2
                s = first_true(r + 2, high, lambda s: scaled_difference(s) >= 0)
                if s % 2 and scaled_difference(s) == 0:
                    raise ArithmeticError(f'Integer survivor: {(p, q, r, e, s, k)}')
                checks += 1
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prime-stop', type=int, default=100, help='Exclusive third-prime cutoff')
    args = parser.parse_args()
    if args.prime_stop <= 7:
        parser.error('Require prime-stop > 7')
    print(f'checked_domain: all cells, r < {args.prime_stop}')
    print(f'exact_sign_searches = {search(args.prime_stop)}')
    print('integer_survivors = 0')


if __name__ == '__main__':
    main()
