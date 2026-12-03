// Exact segmented verification of n = p*q*r^e*s, with 2 <= e <= 25.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = unsigned long;
using Mask = std::uint32_t;
constexpr int first_exponent = 2, last_exponent = 25;
constexpr std::array<int, 17> moduli{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61};
constexpr std::array<int, 17> cross_moduli{3, 5, 7, 11, 13, 17, 19, 23, 31, 41, 47, 53, 67, 71, 73, 79, 83};
constexpr Mask all_exponents = (Mask{1} << (last_exponent - first_exponent + 1)) - 1;
using ResidueMasks = std::array<Mask, cross_moduli.back()>;

struct Cell {
    Word p, q, k, start, stop;
    Word product() const { return p * q; }
    Word count() const { return ((p + 1) / 2) * ((q + 1) / 2); }
};

struct LocalRoots {
    int ell;
    std::vector<bool> table;

    explicit LocalRoots(int prime, bool cross, bool check = false) : ell(prime), table(ell * ell * ell) {
        std::vector<bool> squares(ell);
        for (int x = 0; x < ell; ++x) squares[x * x % ell] = true;
        for (int k = 0; k < ell; ++k) {
            for (int m = 0; m < ell; ++m) {
                for (int b = 0; b < ell; ++b) {
                    if (cross) {
                        table[index(k, m, b)] = direct(k, m, b);
                        continue;
                    }
                    const int a = mod(4 * m * m - k * b * b);
                    const int d = mod(k * b * (b - 1));
                    const int c = mod(4 + k * b * (b - 2));
                    // Solve a*s^2 - 2*d*s - c = 0 for nonzero s in F_ell.
                    bool has_root;
                    if (a == 0) has_root = (d == 0) == (c == 0);
                    else if (c == 0) has_root = d != 0;
                    else has_root = squares[mod(d * d + a * c)];
                    table[index(k, m, b)] = has_root;
                    if (check && direct(k, m, b) != has_root)
                        throw std::logic_error("Local root table mismatch");
                }
            }
        }
    }

    int mod(std::int64_t n) const { return (n % ell + ell) % ell; }
    int index(int k, int m, int b) const { return (k * ell + m) * ell + b; }

    bool direct(int k, int m, int b) const {
        for (int s = 1; s < ell; ++s) {
            const std::int64_t n = m * s, a2 = b * (s + 1);
            if (mod(4 * (n * n - 1) - k * a2 * (a2 - 2)) == 0) return true;
        }
        return false;
    }

    ResidueMasks allow(const Cell& cell, bool cross) const {
        ResidueMasks masks{};
        const int k = cell.k % ell, m = cell.product() % ell, b = cell.count() % ell;
        const int inv2 = (ell + 1) / 2;
        for (int r = 1; r < ell; ++r) {
            const int factor = (r - 1) * inv2 % ell;
            if (cross) {
                std::array<int, last_exponent + 1> powers{1};
                for (int e = 1; e <= last_exponent; ++e) powers[e] = powers[e - 1] * r % ell;
                for (int e = first_exponent; e <= last_exponent; ++e) {
                    int units = 0;
                    for (int j = e - 1; j >= 0; j -= 2) units += powers[j];
                    const int count = (1 + factor * units) % ell;
                    if (table[index(k, m * powers[e] % ell, b * count % ell)])
                        masks[r] |= Mask{1} << (e - first_exponent);
                }
                continue;
            }
            int power = r, earlier = 1, previous = (r + 1) * inv2 % ell;
            for (int e = first_exponent; e <= last_exponent; ++e) {
                const int count = (earlier + factor * power) % ell;
                power = power * r % ell;
                if (table[index(k, m * power % ell, b * count % ell)])
                    masks[r] |= Mask{1} << (e - first_exponent);
                earlier = previous;
                previous = count;
            }
        }
        return masks;
    }
};

std::vector<Word> prime_segment(Word start, Word stop) {
    // Odd-only segment. Every composite has a prime factor below sqrt(stop).
    start |= 1;
    Word bound = 2;
    while (bound * bound < stop) ++bound;
    std::vector<bool> small(bound + 1, true), is_prime((stop - start + 1) / 2, true);
    for (Word p = 3; p <= bound; p += 2) {
        if (!small[p]) continue;
        for (Word j = p * p; j <= bound; j += 2 * p) small[j] = false;
        Word first = std::max(p * p, ((start + p - 1) / p) * p);
        if (first % 2 == 0) first += p;
        for (Word j = first; j < stop; j += 2 * p) is_prime[(j - start) / 2] = false;
    }
    std::vector<Word> primes;
    for (Word j = start; j < stop; j += 2)
        if (is_prime[(j - start) / 2]) primes.push_back(j);
    return primes;
}

void report_survivor(const Cell& cell, Word r, int e, const mpz_class& s) {
    std::cerr << "Odd integer survivor: " << cell.p << ' ' << cell.q << ' ' << r << ' '
              << e << ' ' << s << ' ' << cell.k << '\n';
    throw std::runtime_error("Verify the final base's primality before classifying the survivor");
}

void check_last_base(const Cell& cell, Word r, int e) {
    mpz_class power, root;
    mpz_ui_pow_ui(power.get_mpz_t(), r, e);
    const mpz_class m = power * cell.product();
    const Word c = e % 2 == 0 ? r + 2 : 2 * r + 1;
    const mpz_class count_numerator = power * r + c;
    const Word denominator = 2 * (r + 1);
    if (!mpz_divisible_ui_p(count_numerator.get_mpz_t(), denominator))
        throw std::logic_error("Nonintegral prime-power count");
    const mpz_class b = (count_numerator / denominator) * cell.count();
    const mpz_class a = 4 * m * m - cell.k * b * b;
    if (a <= 0) return;
    const mpz_class d = cell.k * b * (b - 1), constant = 4 + cell.k * b * (b - 2);
    const mpz_class disc = d * d + a * constant;
    if (!mpz_perfect_square_p(disc.get_mpz_t())) return;
    mpz_sqrt(root.get_mpz_t(), disc.get_mpz_t());
    const mpz_class numerator = d + root;
    if (!mpz_divisible_p(numerator.get_mpz_t(), a.get_mpz_t())) return;
    const mpz_class s = numerator / a;
    if (s <= r || mpz_even_p(s.get_mpz_t())) return;
    const mpz_class n = m * s, total = b * ((s + 1) / 2);
    if (n * n - 1 != cell.k * total * (total - 1)) throw std::logic_error("Inconsistent quadratic root");
    report_survivor(cell, r, e, s);
}

void cross_check_last_base(const Cell& cell, Word r, int e) {
    mpz_class power, radical_floor;
    mpz_ui_pow_ui(power.get_mpz_t(), r, e);
    const mpz_class m = power * cell.product(), pair = mpz_class{r} * r;
    mpz_class units = 0, term = power / r;
    for (int j = e - 1; j >= 0; j -= 2) {
        units += term;
        term /= pair;
    }
    const mpz_class b = (1 + units * ((r - 1) / 2)) * cell.count();
    const mpz_class f = 4 * m * m, h = cell.k * b * b;
    if (f <= h) return;

    // Bound s using the first-power ratio window, independently of the discriminant.
    const mpz_class radicand = f * h;
    mpz_sqrt(radical_floor.get_mpz_t(), radicand.get_mpz_t());
    mpz_class high = (h + radical_floor) / (f - h);
    if (high < r + 2) return;
    mpz_class low = ((b - 1) * high - 1) / b + 1;
    if (low < r + 2) low = r + 2;
    if (low > high) return;
    const auto difference = [&](const mpz_class& s) -> mpz_class {
        const mpz_class n = m * s, a2 = b * (s + 1);
        return 4 * (n * n - 1) - cell.k * a2 * (a2 - 2);
    };
    if (difference(high) < 0) return;
    while (low < high) {
        const mpz_class middle = (low + high) / 2;
        if (difference(middle) < 0) low = middle + 1;
        else high = middle;
    }
    if (mpz_odd_p(low.get_mpz_t()) && difference(low) == 0) report_survivor(cell, r, e, low);
}

int main(int argc, char** argv) try {
    if (argc == 2 && std::string(argv[1]) == "--check-tables") {
        for (int ell : moduli) LocalRoots(ell, false, true);
        std::cout << "All local root tables agree with direct substitution.\n";
        return 0;
    }
    const bool cross = argc == 4 && std::string(argv[1]) == "--cross-check";
    if (argc != (cross ? 4 : 3))
        throw std::runtime_error("Expected [--cross-check] START STOP and prefix cells on stdin");
    const auto& active_moduli = cross ? cross_moduli : moduli;
    const Word from = std::stoul(argv[argc - 2]), until = std::stoul(argv[argc - 1]);
    if (from <= static_cast<Word>(active_moduli.back()) || from >= until || until > 456057916)
        throw std::runtime_error("Require maximum sieve modulus < START < STOP <= 456057916");
    const auto primes = prime_segment(from, until);
    std::vector<LocalRoots> local;
    for (int ell : active_moduli) local.emplace_back(ell, cross);
    const auto check = cross ? cross_check_last_base : check_last_base;

    std::uint64_t entries = 0, after_sieve = 0, quadratics = 0;
    int cells = 0;
    Cell cell;
    while (std::cin >> cell.p >> cell.q >> cell.k >> cell.start >> cell.stop) {
        if (cell.p < 3 || cell.p >= cell.q || cell.p >= 1023 || cell.q > 100417 ||
            cell.k < 5 || cell.k > 255 || cell.start != cell.q + 2 ||
            cell.stop <= cell.start || cell.stop > 456057916)
            throw std::runtime_error("Unexpected prefix cell");
        ++cells;
        const auto begin = std::lower_bound(primes.begin(), primes.end(), cell.start);
        const auto end = std::lower_bound(begin, primes.end(), cell.stop);
        if (begin == end) continue;
        entries += end - begin;
        std::array<ResidueMasks, moduli.size()> allowed;
        for (std::size_t j = 0; j < active_moduli.size(); ++j) allowed[j] = local[j].allow(cell, cross);
        for (auto it = begin; it != end; ++it) {
            const Word r = *it;
            Mask keep = all_exponents;
            for (std::size_t j = 0; j < active_moduli.size() && keep; ++j)
                keep &= allowed[j][r % active_moduli[j]];
            if (!keep) continue;
            ++after_sieve;
            while (keep) {
                const int bit = __builtin_ctz(keep);
                keep &= keep - 1;
                ++quadratics;
                check(cell, r, first_exponent + bit);
            }
        }
    }
    if (!std::cin.eof() || cells != 14619) throw std::runtime_error("Incomplete prefix-cell input");
    std::cout << "prime_range = [" << from << ", " << until << ")\n"
              << "primes_in_segment = " << primes.size() << '\n'
              << "cells = " << cells << '\n'
              << "third_prime_entries = " << entries << '\n'
              << "entries_after_sieve = " << after_sieve << '\n'
              << "terminal_tests = " << quadratics << '\n'
              << "integer_survivors = 0\n";
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
