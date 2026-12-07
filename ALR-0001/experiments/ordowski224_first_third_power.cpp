// Exact GMP replay for selected placements of two repeated primes.
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = mpz_class;
using Word = unsigned long;
static_assert(sizeof(long) >= 8, "This verifier requires 64-bit machine words");

Word square_root(Word value) {
    Word root = static_cast<Word>(std::sqrt(static_cast<double>(value)));
    while (root * root > value) --root;
    while ((root + 1) * (root + 1) <= value) ++root;
    return root;
}

std::vector<Word> odd_primes(Word end) {
    std::vector<bool> prime(end + 1, true);
    for (Word p = 3; p * p <= end; p += 2)
        if (prime[p])
            for (Word m = p * p; m <= end; m += 2 * p) prime[m] = false;
    std::vector<Word> result;
    for (Word p = 3; p <= end; p += 2)
        if (prime[p]) result.push_back(p);
    return result;
}

struct PrimeProducts {
    struct Block {
        std::size_t begin, end;
        Integer product = 1;
        std::size_t left = 0, right = 0;
    };
    std::vector<Word> primes;
    std::vector<Block> blocks;

    explicit PrimeProducts(Word cap) : primes(odd_primes(cap)) { build(0, primes.size()); }

    std::size_t build(std::size_t begin, std::size_t end) {
        std::size_t index = blocks.size();
        blocks.push_back({begin, end});
        if (end - begin <= 24) {
            for (auto i = begin; i != end; ++i) blocks[index].product *= primes[i];
        } else {
            auto middle = begin + (end - begin) / 2;
            auto left = build(begin, middle);
            auto right = build(middle, end);
            blocks[index].left = left;
            blocks[index].right = right;
            blocks[index].product = blocks[left].product * blocks[right].product;
        }
        return index;
    }

    Word first(const Integer& n, Word cap, std::size_t index = 0) const {
        const auto& block = blocks[index];
        if (primes[block.begin] > cap) return 0;
        if (primes[block.end - 1] <= cap) {
            Integer gcd;
            mpz_gcd(gcd.get_mpz_t(), n.get_mpz_t(), block.product.get_mpz_t());
            if (gcd == 1) return 0;
        }
        if (!block.left) {
            for (auto i = block.begin; i != block.end && primes[i] <= cap; ++i)
                if (mpz_divisible_ui_p(n.get_mpz_t(), primes[i])) return primes[i];
            return 0;
        }
        Word p = first(n, cap, block.left);
        return p ? p : first(n, cap, block.right);
    }
};

Integer count_squares(Word p, Word e, const Integer& power) {
    Word correction = (e % 2) ? 2 * p + 1 : p + 2;
    Integer numerator = p * power + correction;
    Word divisor = 2 * (p + 1);
    if (!mpz_divisible_ui_p(numerator.get_mpz_t(), divisor))
        throw std::logic_error("Nonintegral prime-power count");
    mpz_divexact_ui(numerator.get_mpz_t(), numerator.get_mpz_t(), divisor);
    return numerator;
}

enum class Placement { first_third, second_third, first_second, first_last, second_last };

Word second_base_cap(Placement placement) {
    switch (placement) {
    case Placement::first_third: return 1604277;
    case Placement::second_third: return 44381;
    case Placement::first_second: return 600217;
    case Placement::first_last: return 334787;
    case Placement::second_last: return 22193;
    }
    throw std::logic_error("Unknown exponent placement");
}

bool ordered_product_sum(const Integer& product, const Integer& sum, Word q, bool bisect) {
    if (sum <= 2*q+1) return false;
    if (!bisect) {
        Integer disc = sum * sum - 4 * product;
        if (disc <= 0 || !mpz_perfect_square_p(disc.get_mpz_t())) return false;
        mpz_sqrt(disc.get_mpz_t(), disc.get_mpz_t());
        const Integer twice_r = sum - disc;
        return twice_r > 2*q && (twice_r.get_ui() % 4 == 2) && mpz_even_p(sum.get_mpz_t());
    }
    Integer lo = q + 2, hi;
    mpz_sqrt(hi.get_mpz_t(), product.get_mpz_t());
    // On r <= sqrt(product), r + product/r decreases strictly.
    while (lo <= hi) {
        const Integer mid = (lo + hi) / 2;
        const Integer difference = mid * (mid - sum) + product;
        if (difference == 0) {
            const Integer s = sum - mid;
            return s > mid && mpz_odd_p(mid.get_mpz_t()) && mpz_odd_p(s.get_mpz_t());
        }
        if (difference > 0) lo = mid + 1;
        else hi = mid - 1;
    }
    return false;
}

bool repeated_last(const Integer& power, const Integer& count, Word r, bool check_perfect_power) {
    if (power <= r || count <= 1
        || (check_perfect_power && !mpz_perfect_power_p(power.get_mpz_t()))) return false;
    for (Word parity : {0UL, 1UL}) {
        const Integer numerator = 2 * count - (parity ? 1 : 2);
        const Integer denominator = power + (parity ? 2 : 1) - 2 * count;
        if (denominator <= 0 || !mpz_divisible_p(numerator.get_mpz_t(), denominator.get_mpz_t()))
            continue;
        const Integer s = numerator / denominator;
        if (s <= r || mpz_even_p(s.get_mpz_t())) continue;
        Integer remainder;
        const Word f = mpz_remove(remainder.get_mpz_t(), power.get_mpz_t(), s.get_mpz_t());
        if (remainder == 1 && f >= 2 && (f % 2) == parity) return true;
    }
    return false;
}

struct Search {
    Word trial_cap;
    const PrimeProducts& primes;
    Placement placement = Placement::first_third;
    bool bisect = false;
    Word points = 0, sum_x = 0, sum_y = 0, prefixes = 0, unresolved = 0, survivors = 0;

    void inspect(const Integer& x, const Integer& y, Word k) {
        ++points;
        sum_x += x.get_ui();
        sum_y += y.get_ui();
        if (x.get_ui() % 4 != 2 || mpz_even_p(y.get_mpz_t()) || x < 2 * 3 * 3 * 5 * 7 * 7 * 11)
            return;
        const Integer n = x / 2;
        const Word p = primes.first(n, placement == Placement::second_third ? 512 : 2046);
        if (!p || (placement != Placement::second_third && placement != Placement::second_last)
                      != bool(mpz_divisible_ui_p(n.get_mpz_t(), p * p))) return;
        const Integer a = (y + 1) / 2;
        Integer t;
        const Word e = mpz_remove(t.get_mpz_t(), n.get_mpz_t(), Integer(p).get_mpz_t());
        const Integer pe = n / t;
        const Integer ap = count_squares(p, e, pe);
        if (!mpz_divisible_p(a.get_mpz_t(), ap.get_mpz_t())) return;
        const Word q = primes.first(t, second_base_cap(placement));
        if (!q || (placement == Placement::first_second || placement == Placement::second_third
                   || placement == Placement::second_last)
                      != bool(mpz_divisible_ui_p(t.get_mpz_t(), q * q))) return;
        Integer remaining;
        const Word j = mpz_remove(remaining.get_mpz_t(), t.get_mpz_t(), Integer(q).get_mpz_t());
        const Integer b = ap * count_squares(q, j, t / remaining);
        if (!mpz_divisible_p(a.get_mpz_t(), b.get_mpz_t())) return;
        const Integer scale = 4 * (n / remaining);
        const Integer F = scale * scale;
        const Integer H = k * b * b;
        if (placement == Placement::first_second) {
            const Word low = (q + 2) * (q + 4), high = (q + 3) * (q + 5);
            if (H >= F || F * low * low >= H * high * high) return;
            ++prefixes;
            const Integer sum = 4 * (a / b) - remaining - 1;
            if (ordered_product_sum(remaining, sum, q, bisect)) {
                ++survivors;
                std::cerr << "Integer survivor K=" << k << ", p=" << p << ", p exponent=" << e
                          << ", q=" << q << ", q exponent=" << j << ", R=" << remaining << '\n';
            }
            return;
        }
        const bool last_repeats = placement == Placement::first_last || placement == Placement::second_last;
        if (last_repeats) {
            if (F <= H || F * (q + 2) * (q + 2) >= H * (q + 3) * (q + 3)) return;
        } else if (F >= H || F * (q + 3) * (q + 3) <= H * (q + 2) * (q + 2)) return;
        Integer radical = F * H;
        mpz_sqrt(radical.get_mpz_t(), radical.get_mpz_t());
        const Integer r_bound = last_repeats ? Integer((H + radical) / (F - H))
                                            : Integer((F + radical) / (H - F));
        ++prefixes;
        const Word r = primes.first(remaining, r_bound > trial_cap ? trial_cap : r_bound.get_ui());
        if (!r) {
            if (r_bound > trial_cap) {
                ++unresolved;
                std::cerr << "Unresolved r search for K=" << k << ", p=" << p
                          << ", p exponent=" << e << ", q=" << q
                          << ", q exponent=" << j << ", cap=" << r_bound << '\n';
            }
            return;
        }
        if (last_repeats) {
            const Integer c = b * ((r + 1) / 2);
            if (r > q && !mpz_divisible_ui_p(remaining.get_mpz_t(), r * r)
                && mpz_divisible_p(a.get_mpz_t(), c.get_mpz_t())
                && repeated_last(remaining / r, a / c, r, bisect)) {
                ++survivors;
                std::cerr << "Integer survivor K=" << k << ", p=" << p << ", p exponent=" << e
                          << ", q=" << q << ", r=" << r << ", s power=" << remaining / r << '\n';
            }
            return;
        }
        Integer s;
        Word f = mpz_remove(s.get_mpz_t(), remaining.get_mpz_t(), Integer(r).get_mpz_t());
        if (!(q < r && s > r && f >= 2) || mpz_even_p(s.get_mpz_t())) return;
        const Integer rf = remaining / s;
        if (b * count_squares(r, f, rf) * ((s + 1) / 2) == a) {
            ++survivors;
            std::cerr << "Integer survivor K=" << k << ", p=" << p << ", p exponent=" << e
                      << ", q=" << q << ", q exponent=" << j << ", r=" << r
                      << ", r exponent=" << f << ", s=" << s << '\n';
        }
    }
};

void scan_bands(Search& search, Word k, const Integer& limit) {
    long root = static_cast<long>(square_root(k));
    const long K = static_cast<long>(k);
    long m = 0, den = 1, digit = root;
    long norm = root * root - K, mixed = root, old_norm = 1;
    Integer p = root, q = 1, u = 1, v = 0;
    while (q <= limit) {
        m = den * digit - m;
        if (K <= m * m || (K - m * m) % den)
            throw std::logic_error("Invalid continued-fraction remainder");
        den = (K - m * m) / den;
        digit = (root + m) / den;
        if (!(0 < digit && digit <= 2 * root))
            throw std::logic_error("Unexpected continued-fraction digit");
        Integer next_p = digit * p + u, next_q = digit * q + v;
        Integer end = next_q - 1;
        if (end > limit) end = limit;
        if (q <= end) {
            Integer bound = (std::labs(norm) * end + (K - 4) * q) / p;
            if (bound > 1000000 || !norm) throw std::logic_error("Unexpected coordinate bound");
            const long stop = bound.get_si();
            for (long b = -stop; b <= stop; ++b) {
                const long disc = K * b * b + norm * (4 - K);
                if (disc < 0) continue;
                const long d = static_cast<long>(square_root(static_cast<Word>(disc)));
                if (d * d != disc) continue;
                for (long sign : {1L, -1L}) {
                    if (sign < 0 && !d) break;
                    const long numerator = sign * d - mixed * b;
                    if (numerator % norm) continue;
                    const long a = numerator / norm;
                    const Integer y = a * q + b * v;
                    if (y < q || y > end) continue;
                    const Integer x = a * p + b * u;
                    if (x > 0) search.inspect(x, y, k);
                }
            }
        }
        const long next_norm = digit * digit * norm + 2 * digit * mixed + old_norm;
        const long next_mixed = digit * norm + mixed;
        if (std::labs(next_norm) > K || std::labs(next_mixed) > K + 1)
            throw std::logic_error("Unexpected norm coefficients");
        old_norm = norm;
        norm = next_norm;
        mixed = next_mixed;
        u = std::move(p); v = std::move(q);
        p = std::move(next_p); q = std::move(next_q);
    }
}

void scan_orbits(Search& search, Word k, const Integer& limit) {
    Word input_k, count;
    Integer u, v;
    if (!(std::cin >> input_k >> u >> v >> count) || input_k != k || u <= 1 || v <= 0
        || u * u - k * v * v != 1 || count == 0)
        throw std::logic_error("Invalid Pell unit");
    std::vector<std::pair<Integer, Integer>> seeds;
    for (Word i = 0; i != count; ++i) {
        Integer x, y;
        if (!(std::cin >> x >> y) || x <= 0 || y <= 0 ||
            x * x - k * y * y != 4 - Integer(k) || u * x - k * v * y > 0)
            throw std::logic_error("Invalid first positive norm point");
        seeds.emplace_back(x, y);
        while (y <= limit) {
            search.inspect(x, y, k);
            Integer next = u * x + k * v * y;
            y = v * x + u * y;
            x = std::move(next);
        }
    }
    std::sort(seeds.begin(), seeds.end());
    if (std::adjacent_find(seeds.begin(), seeds.end()) != seeds.end())
        throw std::logic_error("Duplicate orbit seed");
}

int main(int argc, char** argv) try {
    if (argc < 4 || argc > 7)
        throw std::invalid_argument("Expected FIRST_K STOP_K BITS [TRIAL_CAP] [bands|orbits] [placement]");
    const Word first = std::stoul(argv[1]), stop = std::stoul(argv[2]), bits = std::stoul(argv[3]);
    const Word trial = argc >= 5 ? std::stoul(argv[4]) : 2097152;
    const std::string method = argc >= 6 ? argv[5] : "bands";
    const std::string name = argc == 7 ? argv[6] : "first-third";
    Placement placement = Placement::first_third;
    if (name == "second-third") placement = Placement::second_third;
    if (name == "first-second") placement = Placement::first_second;
    if (name == "first-last") placement = Placement::first_last;
    if (name == "second-last") placement = Placement::second_last;
    if (first < 5 || stop > 656 || first >= stop || !bits || bits > 45953
        || trial < 3 || trial > 10000000 || (method != "bands" && method != "orbits")
        || (name != "first-third" && name != "second-third" && name != "first-second"
            && name != "first-last" && name != "second-last"))
        throw std::invalid_argument("Invalid quotient, height, trial range, or method");
    const PrimeProducts products(std::max(trial, second_base_cap(placement)));
    const Integer limit = (Integer(1) << bits) - 1;
    std::cout << "k\tpoints\tx_mod_sum\ty_mod_sum\tprefixes\tunresolved_r\tsurvivors\n";
    bool incomplete = false;
    for (Word k = first; k < stop; ++k) {
        const Word root = square_root(k);
        if (root * root == k) continue;
        Search search{trial, products, placement, method == "orbits"};
        if (method == "orbits") scan_orbits(search, k, limit);
        else scan_bands(search, k, limit);
        std::cout << k << '\t' << search.points << '\t' << search.sum_x << '\t' << search.sum_y << '\t'
                  << search.prefixes << '\t' << search.unresolved << '\t' << search.survivors << std::endl;
        incomplete |= search.unresolved || search.survivors;
    }
    if (method == "orbits") {
        std::string extra;
        if (std::cin >> extra) throw std::logic_error("Unexpected trailing orbit data");
    }
    return incomplete ? 2 : 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
