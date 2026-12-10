"""Exact finite checks for the prime-power square-count branches."""

from collections import Counter
from itertools import product
from math import isqrt

MAX_PARAMETER = 218
MAX_COUNT_SIDE = MAX_PARAMETER * (MAX_PARAMETER + 4) + 1


def primes_through(stop):
    sieve = bytearray(b'\1') * (stop + 1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(stop) + 1):
        if sieve[p]:
            sieve[p*p::p] = b'\0' * ((stop - p*p)//p + 1)
    return [p for p in range(2, stop + 1) if sieve[p]]


def prime_power_sides():
    """The cofactor of an aligned divisor is one for odd powers, two for powers of two."""
    sides = {}
    for p in primes_through(MAX_COUNT_SIDE):
        value = p
        while value <= MAX_COUNT_SIDE:
            sides[value] = (1, 2) if p == 2 else (1,)
            value *= p
    return sides


def positive_divisors(value):
    for divisor in range(1, isqrt(value) + 1):
        if value % divisor == 0:
            yield divisor
            if divisor * divisor != value:
                yield value // divisor


def polynomial(parameter, cofactor, sign, predecessor):
    local_sign = -sign if predecessor else sign
    return parameter * (parameter + 2*local_sign*cofactor)


def candidate(side, parameter, cofactor, sign, predecessor):
    count = side + int(predecessor)
    n = (side//cofactor)*parameter + sign
    if count >= 4 and n % 2 == 1 and 2*count - 1 < n <= 81*count:
        return n, count
    return None


def from_divisors(sides):
    rows = set()
    for t, u, s, pred in product(range(1, MAX_PARAMETER + 1), (1, 2), (-1, 1), (False, True)):
        value = polynomial(t, u, s, pred)
        if value <= 0:
            continue
        for divisor in positive_divisors(value):
            side = divisor - 1 if pred else divisor + 1
            if u in sides.get(side, ()):
                row = candidate(side, t, u, s, pred)
                if row is not None:
                    rows.add(row)
    return rows


def from_prime_powers(sides):
    rows = set()
    # Generate n from the sign at the prime-power side and test the other
    # divisibility directly on n²-1, without using its reduced polynomial.
    side_cofactors = [(side, u) for side, options in sides.items() for u in options]
    for (side, u), pred, t, sign in product(
        side_cofactors, (False, True), range(1, MAX_PARAMETER + 1), (-1, 1)
    ):
        row = candidate(side, t, u, sign, pred)
        if row is not None:
            n, count = row
            other = count if pred else count - 1
            if (n*n - 1) % other == 0:
                rows.add(row)
    return rows


def factorization(n, primes):
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            exponent = 0
            while n % p == 0:
                n //= p
                exponent += 1
            yield p, exponent
    if n > 1:
        yield n, 1


def real_counts(n, primes):
    closed = slices = 1
    for p, e in factorization(n, primes):
        correction = 2*p + 1 if e % 2 else p + 2
        numerator = p**(e + 1) + correction
        denominator = 2*(p + 1)
        assert numerator % denominator == 0
        closed *= numerator // denominator
        slices *= 1 + ((p - 1)//2)*sum(p**(e - 1 - 2*j) for j in range((e + 1)//2))
    return closed, slices


def main():
    sides = prime_power_sides()
    primary = from_divisors(sides)
    independent = from_prime_powers(sides)
    assert primary == independent
    primes = primes_through(isqrt(max(n for n, _ in primary)))
    agreed = []
    for n, proposed in sorted(primary):
        first, second = real_counts(n, primes)
        assert first == second
        if first == proposed:
            agreed.append((n, proposed, (n*n - 1) % (proposed*(proposed - 1))))
    assert all(remainder != 0 for n, count, remainder in agreed)
    print(f"{len(primary):,} candidate (n,A) pairs from both generators")
    print(f"{len(agreed)} pairs match the true square count, zero counterexamples")
    print(agreed)


if __name__ == "__main__":
    main()
