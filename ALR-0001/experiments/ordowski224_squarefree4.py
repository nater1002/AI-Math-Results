"""Generate all necessary (p, q, K, first r, exclusive last r) cells for four squarefree factors."""

import argparse
from bisect import bisect_left
from collections import Counter
from math import gcd, isqrt
import sys

from ordowski224 import first_true, passes_discriminant, prime_sieve


PRIME_LIMIT = 1_000_000
CEILING_LIMIT = 10**18


def generate_cells(cross_check):
    _, primes = prime_sieve(PRIME_LIMIT)
    stats = Counter()

    def visit(core, count, prefix, quotients):
        remaining = 4 - len(prefix)
        minimum = prefix[-1] + 2 if prefix else 3
        if gcd(core, count) != 1:
            return

        limiting_numerator = 2**remaining * core
        quotients = [k for k in quotients if k * count**2 < limiting_numerator**2]
        if prefix:
            quotients = [k for k in quotients if passes_discriminant(prefix[-1], 1, k)]

        def lower_quotient_floor(start):
            numerator, denominator = core, count
            for index in range(remaining):
                p = start if cross_check else start + 2 * index
                numerator *= 2 * p
                denominator *= p + 1
            return numerator**2 // denominator**2

        quotients = [k for k in quotients if k > lower_quotient_floor(minimum)]
        if not quotients:
            return
        max_quotient = max(quotients)

        def excludes_all(start):
            return lower_quotient_floor(start) >= max_quotient

        upper = minimum
        while not excludes_all(upper):
            upper *= 2
            if upper > CEILING_LIMIT:
                raise ArithmeticError(f"No verified finite endpoint for prefix {prefix}")
        stop = first_true(minimum, upper, excludes_all)
        stats[f"maximum cutoff after {len(prefix)} assigned primes"] = max(
            stop, stats[f"maximum cutoff after {len(prefix)} assigned primes"]
        )
        if remaining == 2:
            p, q = prefix
            for quotient in quotients:
                if cross_check:
                    last = first_true(minimum, stop, lambda r: lower_quotient_floor(r) >= quotient)
                else:
                    last = stop

                def upper_above(r):
                    return 16 * core**2 * r**2 > quotient * count**2 * (r + 1)**2

                if not upper_above(last):
                    continue
                start = first_true(minimum, last, upper_above)
                if start < last:
                    stats["cells"] += 1
                    yield p, q, quotient, start, last
            return

        if stop > PRIME_LIMIT:
            raise ArithmeticError(f"The prime sieve stops before the verified cutoff for {prefix}")
        for index in range(bisect_left(primes, minimum), bisect_left(primes, stop)):
            p = primes[index]
            yield from visit(core * p, count * ((p + 1) // 2), prefix + (p,), quotients)

    # K > (3/2)^8 > 4, K < 4^4, and any square K > 4 would force 4n < K - 4.
    quotients = [k for k in range(5, 256) if isqrt(k)**2 != k]
    yield from visit(1, 1, (), quotients)
    for name, value in sorted(stats.items()):
        print(f"{name} = {value}", file=sys.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cross-check", action="store_true", help="Use alternate cutoff intervals")
    args = parser.parse_args()
    for cell in generate_cells(args.cross_check):
        print(*cell)
