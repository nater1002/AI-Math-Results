"""Generate a superset of four-prime cells using closed-form cutoff bounds.

This module does not import the production search or its interval and prime tools.
The output has the same five columns consumed by the GMP verifier.
"""

from itertools import takewhile
from math import gcd, isqrt
import sys


def odd_primes_below(limit):
    primes = [2]
    for candidate in range(3, limit, 2):
        if all(candidate % p for p in takewhile(lambda p: p * p <= candidate, primes)):
            primes.append(candidate)
    return primes[1:]


def possible_mod_prime_square(p, k):
    if k % p == 0:
        return False
    d = k * (k - 4)
    if d % p == 0:
        return d % (p * p) == 0
    return pow(d, (p - 1) // 2, p) == 1


def cutoff(m, b, remaining, k):
    """Use (1-1/(L+1))^(2t) >= 1-2t/(L+1) for t remaining factors."""
    numerator = ((1 << remaining) * m)**2
    gap = numerator - k * b**2
    if gap <= 0:
        return None
    return (2 * remaining * numerator + gap - 1) // gap - 1


def generate():
    quotients = [k for k in range(5, 256) if isqrt(k)**2 != k]
    p_stop = max(cutoff(1, 1, 4, k) for k in quotients)
    first_rows = []
    for p in odd_primes_below(p_stop):
        a = (p + 1) // 2
        possible = []
        for k in quotients:
            if possible_mod_prime_square(p, k):
                stop = cutoff(p, a, 3, k)
                if stop is not None and p + 2 < stop:
                    possible.append((k, stop))
        if possible:
            first_rows.append((p, a, possible))
    q_stop = max(stop for _, _, row in first_rows for _, stop in row)
    primes = odd_primes_below(q_stop)
    for p, a, row in first_rows:
        for k, stop in row:
            for q in takewhile(lambda q: q < stop, primes):
                if q <= p:
                    continue
                if not possible_mod_prime_square(q, k):
                    continue
                m, b = p * q, a * ((q + 1) // 2)
                if gcd(m, b) != 1:
                    continue
                r_stop = cutoff(m, b, 2, k)
                if r_stop is None:
                    continue
                # For A=16m² and B=k b², the positive root of
                # (A-B)r²-2Br-B=0 is (B+sqrt(AB))/(A-B).
                a2, b2 = 16 * m**2, k * b**2
                r_lo = max(q + 2, (b2 + isqrt(a2 * b2)) // (a2 - b2) + 1)
                if r_lo < r_stop:
                    yield p, q, k, r_lo, r_stop


if __name__ == '__main__':
    count = 0
    for cell in generate():
        count += 1
        print(*cell)
    print(f'independent generator cells = {count}', file=sys.stderr)
