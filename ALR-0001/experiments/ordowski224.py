"""Exact exclusion of three-prime counterexamples to Ordowski's A000224 conjecture."""

import argparse
from bisect import bisect_left
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import isqrt


@dataclass(frozen=True)
class Exponents:
    minimum: int
    tail: bool = False

    def split(self):
        return Exponents(self.minimum), Exponents(self.minimum + 1, tail=True)


@dataclass(frozen=True)
class Bounds:
    lower_ratio: Fraction
    upper_ratio: Fraction
    min_n: int
    min_count: int

    def __mul__(self, other):
        return Bounds(
            self.lower_ratio * other.lower_ratio,
            self.upper_ratio * other.upper_ratio,
            self.min_n * other.min_n,
            self.min_count * other.min_count,
        )


IDENTITY = Bounds(Fraction(1), Fraction(1), 1, 1)


def prime_power(p, exponent):
    power = p**exponent
    correction = 2 * p + 1 if exponent % 2 else p + 2
    count, remainder = divmod(p * power + correction, 2 * (p + 1))
    if remainder:
        raise ArithmeticError(f"Nonintegral square count for {p}^{exponent}")
    return power, count


@cache
def fixed_prime(p, exponents):
    power, count = prime_power(p, exponents.minimum)
    if exponents.tail:
        lower = Fraction(2 * (p + 1) * power, p * power + 2 * p + 1)
        upper = Fraction(2 * (p + 1), p)
    else:
        lower = upper = Fraction(power, count)
    return Bounds(lower, upper, power, count)


@cache
def variable_prime(lower):
    return Bounds(
        Fraction(2 * lower, lower + 1),
        Fraction(2 * (lower + 1), lower),
        lower,
        (lower + 1) // 2,
    )


@cache
def passes_discriminant(p, exponent, quotient):
    if quotient % p == 0:
        return False
    unit = quotient * (quotient - 4)
    if unit == 0:
        return True
    valuation = 0
    while unit % p == 0:
        unit //= p
        valuation += 1
    if valuation >= 2 * exponent:
        return True
    return valuation % 2 == 0 and pow(unit % p, (p - 1) // 2, p) == 1


def possible_quotients(bounds, factors=()):
    lower = bounds.lower_ratio**2
    upper = bounds.upper_ratio**2 * Fraction(bounds.min_count, bounds.min_count - 1)
    for quotient in range(lower.numerator // lower.denominator + 1,
                          (upper.numerator - 1) // upper.denominator + 1):
        root = isqrt(quotient)
        if root**2 == quotient and root >= 3 and 4 * bounds.min_n >= quotient - 4:
            continue
        if all(passes_discriminant(p, exponents.minimum, quotient)
               for p, exponents in factors):
            yield quotient


def first_true(lower, upper, predicate):
    """Locate the first true point of a monotone predicate with a true endpoint."""
    if not predicate(upper):
        raise ArithmeticError("Unverified upper endpoint")
    lower -= 1
    while lower + 1 < upper:
        middle = (lower + upper) // 2
        if predicate(middle):
            upper = middle
        else:
            lower = middle
    return upper


def prime_windows(bounds, minimum, quotient):
    """Half-open ranges for the last prime, for exponent 1 and exponent >= 2."""
    low_num, low_den = bounds.lower_ratio.as_integer_ratio()
    high_num, high_den = bounds.upper_ratio.as_integer_ratio()
    count = bounds.min_count
    limit_low = 4 * low_num**2 - quotient * low_den**2
    limit_high = 4 * high_num**2 - quotient * high_den**2
    # At this endpoint every nonzero limiting gap dominates the 1/r correction.
    ceiling = max(minimum, 32 * max(low_num**2, high_num**2) + 10)

    if limit_high > 0:
        def upper_above(r):
            return 4 * high_num**2 * (count * r + 1)**2 > quotient * (high_den * count * (r + 1))**2

        def lower_at_least(r):
            return 4 * low_num**2 * r**2 >= quotient * (low_den * (r + 1))**2

        start = first_true(minimum, ceiling, upper_above)
        stop = first_true(start, ceiling, lower_at_least) if limit_low > 0 else None
        yield start, stop, 1

    if limit_low < 0:
        def lower_below(r):
            return 4 * low_num**2 * (r + 3)**2 < quotient * (low_den * (r + 2))**2

        def upper_at_most(r):
            return 4 * high_num**2 * (r - 1)**2 <= quotient * (high_den * (r - 2))**2

        start = first_true(minimum, ceiling, lower_below)
        stop = first_true(start, ceiling, upper_at_most) if limit_high < 0 else None
        yield start, stop, 2


def prime_sieve(limit):
    mask = bytearray(b"\1") * limit
    mask[:2] = bytes(2)
    for p in range(2, isqrt(limit - 1) + 1):
        if mask[p]:
            mask[p * p::p] = bytes((limit - 1 - p * p) // p + 1)
    return mask, [p for p in range(3, limit, 2) if mask[p]]


class Search:
    def __init__(self, prime_limit, exponent_cut, exponent_limit, window_limit, cross_check):
        self.prime_limit = prime_limit
        self.exponent_cut = exponent_cut
        self.exponent_limit = exponent_limit
        self.window_limit = window_limit
        self.cross_check = cross_check
        self.sieve, self.primes = prime_sieve(prime_limit)
        self.stats = Counter()
        self.unresolved = []
        self.witnesses = []

    def prime_range(self, minimum, stop):
        left = bisect_left(self.primes, minimum)
        right = bisect_left(self.primes, stop, left)
        return self.primes[left:right]

    def is_prime(self, p):
        if p < self.prime_limit:
            return bool(self.sieve[p])
        return p % 2 == 1 and all(p % d for d in range(3, isqrt(p) + 1, 2))

    def exponent_ranges(self, p, start=1):
        # Choose the initial tail so large bases need fewer exact exponents.
        end = 2
        while end < self.exponent_cut and p**end < 3**self.exponent_cut:
            end += 1
        yield from (Exponents(e) for e in range(start, end))
        yield Exponents(end, tail=True)

    def prime_cutoff(self, prefix, minimum, remaining, factors):
        def eliminated(start):
            bounds = prefix
            for index in range(remaining):
                bounds *= variable_prime(start + 2 * index)
            return next(possible_quotients(bounds, factors), None) is None

        if not eliminated(self.prime_limit):
            return None
        upper = minimum
        while not eliminated(upper):
            upper = min(2 * upper, self.prime_limit)
        return first_true(minimum, upper, eliminated)

    def last_power(self, core_n, core_count, p, start, quotient, prefix):
        """Check both parities after eliminating the unknown power modulo p^(e+1)."""
        scale = 2 * (p + 1)
        for parity in (0, 1):
            correction = 2 * p + 1 if parity else p + 2
            term = core_count * correction
            constant = scale**2 + quotient * term * (term - scale)
            if constant <= 0:
                raise ArithmeticError("Expected a positive power obstruction")
            first = start + (parity - start) % 2
            if self.cross_check:
                # Solve the equation in x = p^e directly, without the valuation filter.
                lead = (scale * core_n)**2 - quotient * (core_count * p)**2
                linear = quotient * core_count * p * (2 * term - scale)
                if lead <= 0:
                    continue
                discriminant = linear**2 + 4 * lead * constant
                root = isqrt(discriminant)
                if root**2 != discriminant:
                    continue
                power, remainder = divmod(linear + root, 2 * lead)
                if remainder:
                    continue
                exponent = 0
                while power > 1 and power % p == 0:
                    exponent += 1
                    power //= p
                if power == 1 and exponent >= first and exponent % 2 == parity:
                    self.witnesses.append((prefix + ((p, Exponents(exponent)),), quotient))
                continue
            modulus = p**(first + 1)
            for exponent in range(first, constant.bit_length(), 2):
                if constant % modulus:
                    break
                self.stats["power_obstruction_survivors"] += 1
                power, count = prime_power(p, exponent)
                total_count = core_count * count
                if (core_n * power)**2 - 1 == quotient * total_count * (total_count - 1):
                    self.witnesses.append((prefix + ((p, Exponents(exponent)),), quotient))
                modulus *= p**2

    def exact_pair(self, factors, bounds, quotients):
        core_n, core_count = bounds.min_n, bounds.min_count
        q = factors[-1][0]
        self.stats["exact_pair_cells"] += 1
        for quotient in quotients:
            lead = 4 * core_n**2 - quotient * core_count**2
            if lead > 0:
                linear = 2 * quotient * core_count * (core_count - 1)
                constant = 4 + quotient * core_count * (core_count - 2)
                discriminant = linear**2 + 4 * lead * constant
                if self.cross_check:
                    # Compare the quadratic directly on integers, independently of isqrt.
                    minimum, maximum = q + 2, max(q + 2, linear + constant + 1)
                    p = first_true(minimum, maximum, lambda r: lead * r**2 >= linear * r + constant)
                    if lead * p**2 == linear * p + constant and p % 2 and self.is_prime(p):
                        self.witnesses.append((factors + ((p, Exponents(1)),), quotient))
                else:
                    root = isqrt(discriminant)
                    p, remainder = divmod(linear + root, 2 * lead)
                    if root**2 == discriminant and remainder == 0 and p > q and p % 2 and self.is_prime(p):
                        self.witnesses.append((factors + ((p, Exponents(1)),), quotient))
            if lead >= 0:
                continue
            if self.cross_check:
                windows = list(prime_windows(bounds, q + 2, quotient))
                if len(windows) != 1 or windows[0][1] is None or windows[0][2] != 2:
                    raise ArithmeticError("Expected one finite higher-power window")
                start, stop, _ = windows[0]
            else:
                center = (4 * core_n**2 + isqrt(4 * core_n**2 * quotient * core_count**2)) // -lead
                start, stop = max(q + 2, center - 1), center + 3
            for p in range(start | 1, stop, 2):
                if self.is_prime(p) and passes_discriminant(p, 2, quotient):
                    self.stats["localized_prime_candidates"] += 1
                    self.last_power(core_n, core_count, p, 2, quotient, factors)

    def split_factor(self, factors):
        return min(
            (index for index, (_, exponents) in enumerate(factors) if exponents.tail),
            key=lambda index: factors[index][0]**factors[index][1].minimum,
        )

    def split_cell(self, factors, index):
        p, exponents = factors[index]
        for child in exponents.split():
            yield factors[:index] + ((p, child),) + factors[index + 1:]

    def fixed_bases(self, factors, quotient):
        bounds = IDENTITY
        for p, exponents in factors:
            bounds *= fixed_prime(p, exponents)
        if quotient not in possible_quotients(bounds, factors):
            return
        self.stats["fixed_base_cells"] += 1
        tails = [index for index, (_, exponents) in enumerate(factors) if exponents.tail]
        if not tails:
            n, count = bounds.min_n, bounds.min_count
            if n**2 - 1 == quotient * count * (count - 1):
                self.witnesses.append((factors, quotient))
            return
        if len(tails) == 1:
            index, = tails
            p, exponents = factors[index]
            core = factors[:index] + factors[index + 1:]
            (p1, e1), (p2, e2) = core
            core_bounds = fixed_prime(p1, e1) * fixed_prime(p2, e2)
            self.last_power(core_bounds.min_n, core_bounds.min_count, p, exponents.minimum, quotient, core)
            return
        index = self.split_factor(factors)
        if factors[index][1].minimum >= self.exponent_limit:
            self.unresolved.append((factors, quotient, "fixed bases"))
            return
        for child in self.split_cell(factors, index):
            self.fixed_bases(child, quotient)

    def second_prime_cell(self, factors, only_quotient=None):
        (p, first), (q, second) = factors
        bounds = fixed_prime(p, first) * fixed_prime(q, second)
        quotients = list(possible_quotients(bounds * variable_prime(q + 2), factors))
        if only_quotient is not None:
            quotients = [k for k in quotients if k == only_quotient]
        if not quotients:
            return
        if not first.tail and not second.tail:
            self.exact_pair(factors, bounds, quotients)
            return
        for quotient in quotients:
            windows = list(prime_windows(bounds, q + 2, quotient))
            if any(stop is None or stop - start > self.window_limit for start, stop, _ in windows):
                index = self.split_factor(factors)
                if factors[index][1].minimum >= self.exponent_limit:
                    self.unresolved.append((factors, quotient, "last prime"))
                    continue
                for child in self.split_cell(factors, index):
                    self.second_prime_cell(child, only_quotient=quotient)
                continue
            for start, stop, exponent_start in windows:
                self.stats["finite_windows"] += 1
                for r in range(start | 1, stop, 2):
                    if not self.is_prime(r) or not passes_discriminant(r, exponent_start, quotient):
                        continue
                    self.stats["window_prime_candidates"] += 1
                    exponents = self.exponent_ranges(r, start=2) if exponent_start == 2 else (Exponents(1),)
                    for tail in exponents:
                        self.fixed_bases(factors + ((r, tail),), quotient)

    def first_prime_cell(self, p, exponents):
        factors = ((p, exponents),)
        cutoff = self.prime_cutoff(fixed_prime(p, exponents), p + 2, 2, factors)
        if cutoff is None:
            if exponents.tail and exponents.minimum < self.exponent_limit:
                for child in exponents.split():
                    self.first_prime_cell(p, child)
            else:
                self.unresolved.append((factors, "middle prime"))
            return
        self.stats["maximum_middle_cutoff"] = max(self.stats["maximum_middle_cutoff"], cutoff)
        for q in self.prime_range(p + 2, cutoff):
            for second in self.exponent_ranges(q):
                self.second_prime_cell(factors + ((q, second),))

    def run(self):
        cutoff = self.prime_cutoff(IDENTITY, 3, 3, ())
        if cutoff is None:
            raise ArithmeticError("No finite first-prime cutoff was verified")
        self.stats["first_prime_cutoff"] = cutoff
        for p in self.prime_range(3, cutoff):
            for exponents in self.exponent_ranges(p):
                self.first_prime_cell(p, exponents)
        for key, value in sorted(self.stats.items()):
            print(f"{key} = {value}")
        print(f"candidate counterexamples = {len(self.witnesses)}")
        print(f"unresolved cells = {len(self.unresolved)}")
        for finding in self.witnesses + self.unresolved:
            print(finding)
        return bool(self.witnesses or self.unresolved)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime-limit", type=int, default=250_000)
    parser.add_argument("--exponent-cut", type=int, default=6)
    parser.add_argument("--exponent-limit", type=int, default=60)
    parser.add_argument("--window-limit", type=int, default=256)
    parser.add_argument("--cross-check", action="store_true", help="Invert exact-pair inequalities by bisection")
    args = parser.parse_args()
    if args.prime_limit < 11 or not 2 <= args.exponent_cut <= args.exponent_limit or args.window_limit < 1:
        parser.error("Require prime limit >= 11, 2 <= exponent cut <= exponent limit, and a positive window limit")
    search = Search(args.prime_limit, args.exponent_cut, args.exponent_limit, args.window_limit, args.cross_check)
    return search.run()


if __name__ == "__main__":
    raise SystemExit(main())
