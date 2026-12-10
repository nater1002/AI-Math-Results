// Exact outward-rounded searches for the quotient-1822 upper prime band.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include "ordowski224_quotient1822_intervals.hpp"
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

using namespace ordowski224;

constexpr int prime_start = 6918;
constexpr int prime_stop = 9200;
constexpr int last_stop = 938059;
constexpr int anchor_start = 9;

void check_bound(const std::vector<int>& prime) {
    if (prime.size() < 4 || power(prime[0], 8) <= 81 * mpz_class(static_cast<unsigned long>(scale))) {
        throw std::logic_error("insufficient lower count bound");
    }
    // C∞/K times the three largest possible local limits.
    mpz_class numerator = 16384;
    mpz_class denominator = 9 * quotient;
    for (int i = 0; i < 3; ++i) {
        numerator *= power(prime[i]+1, 2);
        denominator *= power(prime[i], 2);
    }
    const auto p2 = power(prime[0], 2);
    if (numerator * p2 > denominator * (p2-4)) {
        throw std::logic_error("first-power case not excluded");
    }
    numerator *= power(last_stop+1, 2);
    denominator *= power(last_stop, 2);
    if (numerator * p2 > denominator * (p2-4)) {
        throw std::logic_error("last-prime bound does not cover this band");
    }
}

using Factors = std::array<const Prime*, 4>;

struct Results {
    Word prefixes = 0;
    Word coarse = 0;
    Word survivors = 0;
};

Interval coarse_product(Interval head, const Factors& factors) {
    for (const auto* factor : factors) {
        head = multiply(head, coarse(*factor));
    }
    return head;
}

void refine(const Factors& factors, int a, Interval head, std::size_t used,
            std::array<int, 4>& exponents, Results& results) {
    auto rest = head;
    for (std::size_t j = used; j < factors.size(); ++j) {
        rest = multiply(rest, coarse(*factors[j]));
    }
    if (!overlaps(rest)) {
        return;
    }
    if (used == factors.size()) {
        ++results.survivors;
        std::cout << "candidate " << a;
        for (std::size_t j = 0; j < factors.size(); ++j) {
            std::cout << ' ' << factors[j]->value << ' ' << exponents[j];
        }
        std::cout << '\n';
        return;
    }
    for (int e = 2; e <= exponent_tail; ++e) {
        exponents[used] = e;
        refine(factors, a, multiply(head, factors[used]->exact[e-2]), used+1, exponents, results);
    }
}

void prefix_cell(const Factors& factors, const std::vector<Interval>& anchors, std::size_t a,
                 Results& results) {
    ++results.coarse;
    std::array<int, 4> exponents{};
    refine(factors, anchor_start + static_cast<int>(a), anchors[a], 0, exponents, results);
}

void pair_cell(const Factors& f, const std::vector<Interval>& anchors, std::size_t a, Results& results) {
    ++results.coarse;
    const auto tail = multiply(coarse(*f[2]), coarse(*f[3]));
    for (int i = 0; i <= exponent_tail-2; ++i) {
        for (int j = 0; j <= exponent_tail-2; ++j) {
            const auto head = multiply(anchors[a], multiply(f[0]->exact[i], f[1]->exact[j]));
            if (!overlaps(multiply(head, tail))) {
                continue;
            }
            for (int k = 0; k <= exponent_tail-2; ++k) {
                for (int l = 0; l <= exponent_tail-2; ++l) {
                    if (overlaps(multiply(head, multiply(f[2]->exact[k], f[3]->exact[l])))) {
                        ++results.survivors;
                        std::cout << "candidate " << anchor_start+a << ' ' << f[0]->value << ' ' << i+2
                                  << ' ' << f[1]->value << ' ' << j+2 << ' ' << f[2]->value << ' ' << k+2
                                  << ' ' << f[3]->value << ' ' << l+2 << '\n';
                    }
                }
            }
        }
    }
}

void prefix_cells(const std::vector<Prime>& primes, const std::vector<Interval>& anchors,
                  std::size_t i, std::size_t j, std::size_t k, Results& results) {
    for (std::size_t a = 0; a < anchors.size(); ++a) {
        auto product = multiply(multiply(multiply(anchors[a], coarse(primes[i])), coarse(primes[j])), coarse(primes[k]));
        if (multiply_up(product.hi, primes[k+1].cap) <= scaled_floor) {
            continue;
        }
        const auto first = primes.begin() + k+1;
        const auto stop = std::partition_point(first, primes.end(), [&](const Prime& p) {
            return scaled_floor < multiply_up(product.hi, p.cap);
        });
        const auto start = std::partition_point(first, stop, [&](const Prime& p) {
            return scale <= multiply_down(product.lo, p.exact.front().lo);
        });
        for (auto s = start; s != stop; ++s) {
            prefix_cell({&primes[i], &primes[j], &primes[k], &*s}, anchors, a, results);
        }
    }
}

void tuple_cells(const std::vector<Prime>& primes, const std::vector<Interval>& anchors,
                 std::size_t i, std::size_t j, std::size_t k, Word prefix_cap, Results& results) {
    for (std::size_t s = k+1; s < primes.size(); ++s) {
        if (multiply_up(prefix_cap, primes[s].cap) <= scaled_floor) {
            break;
        }
        const Factors factors{&primes[i], &primes[j], &primes[k], &primes[s]};
        auto a = std::partition_point(anchors.begin(), anchors.end(), [&](Interval anchor) {
            return coarse_product(anchor, factors).hi <= scaled_floor;
        });
        while (a != anchors.end() && coarse_product(*a, factors).lo < scale) {
            pair_cell(factors, anchors, a - anchors.begin(), results);
            ++a;
        }
    }
}

Results search(const std::vector<Prime>& primes, const std::vector<Interval>& anchors,
               int start, int stop, bool use_prefix) {
    Results results;
    const auto end = primes.size();
    for (std::size_t i = 0; i+3 < end && primes[i].value < stop; ++i) {
        if (primes[i].value < start) {
            continue;
        }
        const auto a = multiply_up(anchors.back().hi, primes[i].cap);
        for (std::size_t j = i+1; j+2 < end; ++j) {
            const auto b = multiply_up(a, primes[j].cap);
            if (multiply_up(multiply_up(b, primes[j+1].cap), primes[j+2].cap) <= scaled_floor) {
                break;
            }
            for (std::size_t k = j+1; k+1 < end; ++k) {
                const auto c = multiply_up(b, primes[k].cap);
                if (multiply_up(c, primes[k+1].cap) <= scaled_floor) {
                    break;
                }
                ++results.prefixes;
                if (use_prefix) {
                    prefix_cells(primes, anchors, i, j, k, results);
                } else {
                    tuple_cells(primes, anchors, i, j, k, c, results);
                }
            }
        }
    }
    return results;
}

} // namespace

int main(int argc, char* argv[]) {
    if (argc != 4) {
        std::cerr << "usage: windows START STOP prefix|tuple\n";
        return 2;
    }
    const int start = std::stoi(argv[1]);
    const int stop = std::stoi(argv[2]);
    const std::string route = argv[3];
    if (start < prime_start || stop > prime_stop || start >= stop || (route != "prefix" && route != "tuple")) {
        std::cerr << "invalid search band or route\n";
        return 2;
    }
    const auto primes = euler_primes(prime_start, last_stop);
    if (primes != reciprocity_primes(prime_start, last_stop)) {
        throw std::logic_error("prime generators disagree");
    }
    check_bound(primes);
    const bool use_prefix = route == "prefix";
    const auto anchors = anchor_intervals(scaled(16384, 9*quotient).hi, use_prefix, anchor_start);
    const auto result = search(make_primes(primes, use_prefix), anchors, start, stop, use_prefix);
    std::cout << route << '\t' << start << '\t' << stop << '\t' << primes.size() << '\t'
              << result.prefixes << '\t' << result.coarse << '\t' << result.survivors << '\n';
    return result.survivors == 0 ? 0 : 1;
}
