#pragma once

#include <gmpxx.h>

#include <array>
#include <cstdint>
#include <vector>

namespace ordowski224 {

using Word = std::uint64_t;
using Wide = __uint128_t;

constexpr int quotient = 1822;
constexpr int discriminant = quotient * (quotient - 4);
constexpr int anchor_tail = 40;
constexpr int exponent_tail = 5;
constexpr Word scale = Word{1} << 60;
constexpr Word scaled_floor = scale - 1;

static_assert(sizeof(unsigned long) >= sizeof(Word));

struct Interval {
    Word lo;
    Word hi;
};

Word multiply_down(Word left, Word right) {
    return static_cast<Word>((Wide{left} * right) >> 60);
}

Word multiply_up(Word left, Word right) {
    return static_cast<Word>((Wide{left} * right + scaled_floor) >> 60);
}

Interval multiply(Interval left, Interval right) {
    return {multiply_down(left.lo, right.lo), multiply_up(left.hi, right.hi)};
}

bool overlaps(Interval interval) {
    return interval.lo < scale && scaled_floor < interval.hi;
}

mpz_class power(int base, int exponent) {
    mpz_class result;
    mpz_ui_pow_ui(result.get_mpz_t(), base, exponent);
    return result;
}

Interval scaled(const mpz_class& numerator, const mpz_class& denominator) {
    const mpz_class integral = numerator * static_cast<unsigned long>(scale);
    const mpz_class lo = integral / denominator;
    const mpz_class hi = (integral + denominator - 1) / denominator;
    return {lo.get_ui(), hi.get_ui()};
}

mpz_class valuation_count(int p, int exponent) {
    mpz_class count = 1;
    for (int f = exponent - 1; f >= 0; f -= 2) {
        count += ((p - 1)/2) * power(p, f);
    }
    return count;
}

Interval anchor(int exponent, bool closed_formula) {
    const auto p = power(3, exponent);
    if (!closed_formula) {
        const mpz_class m = 16 * p;
        const auto c = valuation_count(3, exponent);
        return scaled(m*m, quotient*c*c);
    }
    const mpz_class numerator = 128 * p;
    const mpz_class denominator = 3 * p + (exponent % 2 ? 7 : 5);
    return scaled(numerator * numerator, quotient * denominator * denominator);
}

Interval local(int prime, int exponent, bool closed_formula) {
    const mpz_class pp = power(prime, exponent);
    if (!closed_formula) {
        const mpz_class c = 2 * valuation_count(prime, exponent);
        return scaled(pp*pp, c*c);
    }
    const mpz_class numerator = (prime + 1) * pp;
    const mpz_class denominator = prime * pp + (exponent % 2 ? 2*prime+1 : prime+2);
    return scaled(numerator * numerator, denominator * denominator);
}

struct Prime {
    int value;
    Word cap;
    std::array<Interval, exponent_tail - 1> exact;
};

std::vector<bool> sieve(int stop) {
    std::vector<bool> prime(stop, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p*p < stop; ++p) {
        if (prime[p]) {
            for (int m = p*p; m < stop; m += p) {
                prime[m] = false;
            }
        }
    }
    return prime;
}

int modular_power(int a, int e, int modulus) {
    std::int64_t result = 1;
    std::int64_t base = a % modulus;
    for (; e != 0; e /= 2) {
        if (e % 2) {
            result = result * base % modulus;
        }
        base = base * base % modulus;
    }
    return static_cast<int>(result);
}

std::vector<int> euler_primes(int start, int stop) {
    const auto prime = sieve(stop);
    std::vector<int> result;
    for (int p = (start | 1); p < stop; p += 2) {
        if (prime[p] && modular_power(discriminant, (p-1)/2, p) == 1) {
            result.push_back(p);
        }
    }
    return result;
}

std::vector<bool> squares(int prime) {
    std::vector<bool> result(prime, false);
    for (int i = 1; i <= prime/2; ++i) {
        result[i*i % prime] = true;
    }
    return result;
}

std::vector<int> reciprocity_primes(int start, int stop) {
    int divisor_stop = 2;
    while (divisor_stop <= (stop-1)/divisor_stop) {
        ++divisor_stop;
    }
    const auto possible_divisor = sieve(divisor_stop);
    std::vector<int> divisors;
    for (int d = 3; d < divisor_stop; d += 2) {
        if (possible_divisor[d]) {
            divisors.push_back(d);
        }
    }
    const auto at101 = squares(101);
    const auto at911 = squares(911);
    std::vector<int> result;
    for (int p = (start | 1); p < stop; p += 2) {
        const bool symbol911 = at911[p % 911] != (p % 4 == 3);
        if (at101[p % 101] != symbol911) {
            continue;
        }
        bool prime = true;
        for (const int d : divisors) {
            if (d*d > p) {
                break;
            }
            if (p % d == 0) {
                prime = false;
                break;
            }
        }
        if (prime) {
            result.push_back(p);
        }
    }
    return result;
}

std::vector<Prime> make_primes(const std::vector<int>& values, bool closed_formula) {
    std::vector<Prime> primes;
    for (const int p : values) {
        const auto cap = scaled(power(p+1, 2), power(p, 2)).hi;
        Prime factor{p, cap, {}};
        for (int e = 2; e <= exponent_tail; ++e) {
            factor.exact[e-2] = local(p, e, closed_formula);
        }
        factor.exact.back().hi = cap;
        primes.push_back(factor);
    }
    return primes;
}

std::vector<Interval> anchor_intervals(Word cap, bool closed_formula, int start) {
    std::vector<Interval> anchors;
    for (int e = start; e <= anchor_tail; ++e) {
        anchors.push_back(anchor(e, closed_formula));
    }
    anchors.back().hi = cap;
    return anchors;
}

Interval coarse(const Prime& factor) {
    return {factor.exact.front().lo, factor.cap};
}

} // namespace ordowski224
