// Exhaust the last two primes for n = p*q*r*s^e, p < q < r < s, e >= 2.
#include <algorithm>
#include <array>
#include <climits>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <vector>

using Word = unsigned long;
using Wide = unsigned __int128;
using SignedWide = __int128;
static_assert(ULONG_MAX == UINT64_MAX);
constexpr Word scale = Word{1} << 62;

struct Cell {
    Word p, q, k, start, stop;
};

struct Counts {
    Word third_primes = 0;
    Word tested_r = 0;
    Word candidate_s = 0;
    Word exact_centers = 0;
    Word modular_survivors = 0;
    Word exponent_checks = 0;
    Word quadratic_checks = 0;
    Word roots = 0;
};

class OddPrimes {
public:
    explicit OddPrimes(Word limit) : limit_(limit), composite_((limit + 1) / 2) {
        for (Word p = 3; p * p < limit; p += 2) {
            if (composite_[p / 2]) continue;
            for (Word i = p * p / 2; i < composite_.size(); i += p) composite_[i] = true;
        }
        for (Word p = 3; p < limit; p += 2) {
            if (!composite_[p / 2]) primes.push_back(static_cast<std::uint32_t>(p));
        }
    }

    // Beyond the sieve keep all odd values. Testing composites only adds work.
    bool can_be_prime(Word odd) const {
        return odd >= limit_ || !composite_[odd / 2];
    }

    std::vector<std::uint32_t> primes;

private:
    Word limit_;
    std::vector<bool> composite_;
};

mpz_class square_root(const mpz_class& x) {
    mpz_class root;
    mpz_sqrt(root.get_mpz_t(), x.get_mpz_t());
    return root;
}

void test_exponents(const Cell& cell, Word r, Word count, const mpz_class& s,
                    unsigned parity, bool alternate, Counts& stats) {
    ++stats.modular_survivors;
    const mpz_class v = 2 * (s + 1);
    mpz_class correction = s + 2;
    if (parity) correction = 2 * s + 1;
    const mpz_class term = count * correction;
    const mpz_class constant = v * v + cell.k * term * (term - v);
    if (constant <= 0) throw std::logic_error("Expected a positive affine obstruction");
    const mpz_class core = mpz_class(cell.p * cell.q) * r;
    if (alternate) {
        ++stats.quadratic_checks;
        // Solve the scaled original equation in x = s^e directly.
        const mpz_class scaled_core = v * core;
        const mpz_class slope = count * s;
        const mpz_class leading = scaled_core * scaled_core - cell.k * slope * slope;
        if (leading <= 0) return;
        const mpz_class linear = cell.k * slope * (2 * term - v);
        const mpz_class discriminant = linear * linear + 4 * leading * constant;
        const mpz_class root = square_root(discriminant);
        if (root * root != discriminant) return;
        const mpz_class numerator = linear + root;
        const mpz_class denominator = 2 * leading;
        if (!mpz_divisible_p(numerator.get_mpz_t(), denominator.get_mpz_t())) return;
        mpz_class x = numerator / denominator;
        Word exponent = 0;
        while (x > 1 && mpz_divisible_p(x.get_mpz_t(), s.get_mpz_t())) {
            x /= s;
            ++exponent;
        }
        if (x == 1 && exponent >= 2 && exponent % 2 == parity) {
            ++stats.roots;
            std::cout << "candidate " << cell.p << ' ' << cell.q << ' ' << r << ' '
                      << s << ' ' << exponent << ' ' << cell.k << '\n';
        }
        return;
    }
    const mpz_class step = s * s;
    mpz_class power = step;
    if (parity) power *= s;
    mpz_class divisor = s * power;
    for (Word e = 2 + parity; divisor <= constant; e += 2) {
        if (!mpz_divisible_p(constant.get_mpz_t(), divisor.get_mpz_t())) break;
        ++stats.exponent_checks;
        const mpz_class scaled = s * power + correction;
        if (!mpz_divisible_p(scaled.get_mpz_t(), v.get_mpz_t())) {
            throw std::logic_error("Nonintegral prime-power square-count formula");
        }
        const mpz_class total_count = count * (scaled / v);
        const mpz_class n = core * power;
        if (n * n - 1 == cell.k * total_count * (total_count - 1)) {
            ++stats.roots;
            std::cout << "candidate " << cell.p << ' ' << cell.q << ' ' << r << ' '
                      << s << ' ' << e << ' ' << cell.k << '\n';
        }
        power *= step;
        divisor *= step;
    }
}

void test_large_center(const Cell& cell, Word r, Word count, const OddPrimes& primes, bool alternate, Counts& stats) {
    ++stats.exact_centers;
    const mpz_class a = mpz_class(2 * cell.p * cell.q) * r;
    const mpz_class a2 = a * a;
    const mpz_class b2 = mpz_class(cell.k) * count * count;
    if (b2 <= a2) throw std::logic_error("Nonpositive window denominator");
    const mpz_class center = (a2 + square_root(a2 * b2)) / (b2 - a2);
    const mpz_class candidate_start = center - 1;
    const mpz_class minimum = r + 2;
    mpz_class start = std::max(candidate_start, minimum);
    if (mpz_even_p(start.get_mpz_t())) ++start;
    const mpz_class last = center + 2;
    const mpz_class c0 = 4 + mpz_class(cell.k) * count * (count - 2);
    const mpz_class c1 = 1 + mpz_class(cell.k) * count * (count - 1);
    for (mpz_class s = start; s <= last; s += 2) {
        if (s.fits_ulong_p() && !primes.can_be_prime(s.get_ui())) continue;
        ++stats.candidate_s;
        if (mpz_divisible_p(c1.get_mpz_t(), s.get_mpz_t())) test_exponents(cell, r, count, s, 0, alternate, stats);
        if (mpz_divisible_p(c0.get_mpz_t(), s.get_mpz_t())) test_exponents(cell, r, count, s, 1, alternate, stats);
    }
}

void search_cell(const Cell& cell, const OddPrimes& primes, bool exact, Counts& stats) {
    const Word m = cell.p * cell.q;
    const Word b = ((cell.p + 1) / 2) * ((cell.q + 1) / 2);
    const mpz_class scaled_b = mpz_class(scale) * b;
    const mpz_class scaled_k = cell.k * scaled_b * scaled_b;
    const mpz_class j_big = square_root(scaled_k) / (4 * m);
    if (!j_big.fits_ulong_p() || j_big >= scale) throw std::logic_error("Invalid core ratio");
    const Word j = j_big.get_ui();
    auto start = std::lower_bound(primes.primes.begin(), primes.primes.end(), cell.start);
    auto stop = std::lower_bound(start, primes.primes.end(), cell.stop);
    stats.third_primes += stop - start;
    for (auto it = start; it != stop; ++it) {
        const Word r = *it;
        if (r % cell.p == cell.p - 1 || r % cell.q == cell.q - 1) continue;
        const Word count = b * ((r + 1) / 2);
        ++stats.tested_r;
        // The alternate verifier always obtains the exact floor in GMP.
        const SignedWide d = SignedWide(j) * (r + 1) - SignedWide(scale) * r;
        if (exact || d <= 0) {
            test_large_center(cell, r, count, primes, exact, stats);
            continue;
        }
        const Wide numerator = Wide(scale) * r;
        const Wide low = numerator / (d + r + 1);
        const Wide high = numerator / d;
        if (high >= std::numeric_limits<Word>::max() - 3 || high - low > 8) {
            test_large_center(cell, r, count, primes, exact, stats);
            continue;
        }
        const Word min_s = std::max(Word(low) - 1, r + 2);
        const Word max_s = Word(high) + 2;
        const Wide c0 = 4 + Wide(cell.k) * count * (count - 2);
        const Wide c1 = 1 + Wide(cell.k) * count * (count - 1);
        for (Word s = min_s | 1; s <= max_s; s += 2) {
            if (!primes.can_be_prime(s)) continue;
            ++stats.candidate_s;
            if (c1 % s == 0) test_exponents(cell, r, count, mpz_class(s), 0, false, stats);
            if (c0 % s == 0) test_exponents(cell, r, count, mpz_class(s), 1, false, stats);
        }
    }
}

int main(int argc, char** argv) {
    const bool exact = argc == 2 && std::string_view(argv[1]) == "--cross-check";
    if (argc > 2 || (argc == 2 && !exact)) return 2;
    std::vector<Cell> cells;
    Word limit = 0;
    Cell cell{};
    while (std::cin >> cell.p) {
        if (!(std::cin >> cell.q >> cell.k >> cell.start >> cell.stop) ||
            cell.p < 3 || cell.p >= cell.q || cell.p >= (Word{1} << 12) || cell.q >= (Word{1} << 18) ||
            !(cell.p % 2) || !(cell.q % 2) || cell.k <= 4 || cell.k >= 256 ||
            cell.start < cell.q + 2 || cell.start >= cell.stop || cell.stop > UINT32_MAX) {
            std::cerr << "Invalid one-power search cell\n";
            return 2;
        }
        cells.push_back(cell);
        limit = std::max(limit, cell.stop);
    }
    if (!std::cin.eof() || cells.empty()) return 2;
    try {
        const OddPrimes primes(limit);
        Counts stats;
        for (const Cell& row : cells) search_cell(row, primes, exact, stats);
        std::cout << "cells = " << cells.size() << '\n'
                  << "sieve limit = " << limit << '\n'
                  << "third primes = " << stats.third_primes << '\n'
                  << "third primes after gcd filter = " << stats.tested_r << '\n'
                  << "candidate last bases = " << stats.candidate_s << '\n'
                  << "exact window fallbacks = " << stats.exact_centers << '\n'
                  << "affine mod-s checks passed = " << stats.modular_survivors << '\n'
                  << "exact exponent checks = " << stats.exponent_checks << '\n'
                  << "exact quadratic checks = " << stats.quadratic_checks << '\n'
                  << "integer witnesses = " << stats.roots << '\n';
        return stats.roots != 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
