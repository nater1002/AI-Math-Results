// Invert the last-prime ratio without a height bound on the last prime.
#include "ordowski224_quotient1822_intervals.hpp"

#include <algorithm>
#include <array>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>

namespace {

using namespace ordowski224;

constexpr int lowest_first = 4657;
constexpr int lower_first = 4673;
constexpr int prior_first = 4687;
constexpr int upper_first = 6918;
constexpr int anchor_start = 8;
constexpr Word unbounded = std::numeric_limits<Word>::max();

struct CandidatePrime {
    Prime repeated;
    Interval first;
};

struct Window {
    Word start, stop;
};

struct Exponent {
    int minimum;
    bool tail;
};

using Prefix = std::array<const CandidatePrime*,3>;
using Exponents = std::array<Exponent,3>;

struct Run {
    int cache_stop;
    Word prefixes = 0;
    Word anchor_cells = 0;
    Word window_splits = 0;
    Word windows = 0;
    Word trial_primes = 0;
    Word wide = 0;
    Word cells = 0;
};

std::vector<CandidatePrime> candidates(const std::vector<int>& values, bool closed_formula) {
    std::vector<CandidatePrime> result;
    for (const auto& p : make_primes(values, closed_formula)) {
        result.push_back({p, local(p.value, 1, closed_formula)});
    }
    return result;
}

void verify_low_bounds(const std::vector<int>& primes, int cache_stop) {
    if (primes.size() < 3 || primes[0] < lowest_first) {
        throw std::logic_error("insufficient admissible primes");
    }
    const auto p2 = power(primes[0], 2);
    const mpz_class num = 16384 * power(primes[0]+1, 2) * power(primes[1]+1, 2);
    const mpz_class den = 9 * quotient * p2 * power(primes[1], 2);
    if (num * p2 > den * (p2-4)) {
        throw std::logic_error("two repeated factors cannot yet be excluded");
    }
    if (num * power(cache_stop+1, 4) * p2 > den * power(cache_stop, 4) * (p2-4)) {
        throw std::logic_error("cache does not cover the third-prime upper bound");
    }
    if (54 * mpz_class(static_cast<unsigned long>(scale)) >= power(primes[0], 6)) {
        throw std::logic_error("insufficient count floor");
    }
}

Word ceil_div(Word numerator, Word denominator) {
    return numerator / denominator + (numerator % denominator != 0);
}

Window inverse_window(Interval density, Word threshold, bool first_power) {
    const auto lower = density.lo;
    const auto upper = density.hi;
    if (first_power) {
        if (upper <= scale) {
            return {0, 0};
        }
        const Word base = 2 * (upper - 1) / (upper - scale);
        const Word stop = lower > scale ? ceil_div(2 * lower, lower - scale) : unbounded;
        return {std::max(threshold, base > 1 ? base - 1 : 0), stop};
    }
    if (lower >= scale) {
        return {0, 0};
    }
    const Word base = 2 * lower / (scale - lower);
    const Word stop = upper < scale ? 2 + ceil_div(2 * upper, scale - upper) : unbounded;
    return {std::max(threshold, base > 1 ? base - 1 : 0), stop};
}

const auto at101 = squares(101);
const auto at911 = squares(911);
const auto small_prime = sieve(1000);

bool large_prime_filter(Word p) {
    if (p % 2 == 0 || at101[p % 101] != (at911[p % 911] != (p % 4 == 3))) {
        return false;
    }
    for (int divisor = 3; divisor < 1000; divisor += 2) {
        if (small_prime[divisor] && p % divisor == 0) {
            return false;
        }
    }
    return true;
}

CandidatePrime large_factor(Word prime) {
    const mpz_class p = static_cast<unsigned long>(prime);
    mpz_class power = p;
    CandidatePrime factor{};
    factor.first = scaled(p*p, (p+1)*(p+1));
    factor.repeated.cap = scaled((p+1)*(p+1), p*p).hi;
    for (int exponent = 2; exponent <= exponent_tail; ++exponent) {
        power *= p;
        const mpz_class numerator = (p+1)*power;
        const mpz_class correction = exponent % 2 ? mpz_class(2*p+1) : mpz_class(p+2);
        const mpz_class denominator = p*power+correction;
        factor.repeated.exact[exponent-2] = scaled(numerator*numerator, denominator*denominator);
    }
    factor.repeated.exact.back().hi = factor.repeated.cap;
    return factor;
}

Interval factor_bounds(const CandidatePrime& prime, Exponent exponent) {
    if (exponent.minimum == 1) {
        return prime.first;
    }
    auto bounds = prime.repeated.exact[exponent.minimum-2];
    if (exponent.tail) {
        bounds.hi = prime.repeated.cap;
    }
    return bounds;
}

Interval prefix_bounds(const Prefix& factors, Interval initial, const Exponents& exps) {
    for (std::size_t i = 0; i < factors.size(); ++i) {
        initial = multiply(initial, factor_bounds(*factors[i], exps[i]));
    }
    return initial;
}

int split_index(const Prefix& factors, const Exponents& exps) {
    Word largest = 0;
    int selected = -1;
    for (int i = 0; i < 3; ++i) {
        if (!exps[i].tail || exps[i].minimum >= exponent_tail) {
            continue;
        }
        const auto bounds = factor_bounds(*factors[i], exps[i]);
        if (selected < 0 || bounds.hi - bounds.lo > largest) {
            largest = bounds.hi - bounds.lo;
            selected = i;
        }
    }
    return selected;
}

void print_box(const std::string& title, const Prefix& factors, int a,
               const Exponents& exponents, bool first, Window window) {
    std::cout << title << '\t' << a;
    // The negative of an exponent denotes its infinite tail.
    for (std::size_t i = 0; i < factors.size(); ++i) {
        const auto exponent = exponents[i];
        std::cout << '\t' << factors[i]->repeated.value << '\t' << (exponent.tail ? -1 : 1)*exponent.minimum;
    }
    std::cout << '\t' << first << '\t' << window.start << '\t' << window.stop << '\n';
}

void inspect_s(const Prefix& factors, int a, Interval anchor, Exponents exps,
               bool first, Word s, const CandidatePrime& last, Run& run) {
    const auto density = prefix_bounds(factors, anchor, exps);
    if (!overlaps(multiply(density, first ? last.first : coarse(last.repeated)))) {
        return;
    }
    const int i = split_index(factors, exps);
    if (i >= 0) {
        exps[i].tail = false;
        inspect_s(factors, a, anchor, exps, first, s, last, run);
        exps[i].tail = true;
        ++exps[i].minimum;
        inspect_s(factors, a, anchor, exps, first, s, last, run);
        return;
    }
    if (first || std::any_of(last.repeated.exact.begin(), last.repeated.exact.end(), [&](Interval e) {
        return overlaps(multiply(density, e));
    })) {
        ++run.cells;
        print_box("point", factors, a, exps, first, {s, s+1});
    }
}

using PrimeIterator = std::vector<CandidatePrime>::const_iterator;

PrimeIterator at_least(const std::vector<CandidatePrime>& primes, Word threshold) {
    return std::lower_bound(primes.begin(), primes.end(), threshold, [](const CandidatePrime& p, Word s) {
        return static_cast<Word>(p.repeated.value) < s;
    });
}

std::pair<PrimeIterator, PrimeIterator> ordered_window(const std::vector<CandidatePrime>& primes,
                                                     Word threshold, Interval v, bool first) {
    const auto after_third = at_least(primes, threshold);
    if (first) {
        const auto stop = std::partition_point(after_third, primes.end(), [&](const CandidatePrime& p) {
            return multiply_down(v.lo, p.first.lo) < scale;
        });
        const auto start = std::partition_point(after_third, stop, [&](const CandidatePrime& p) {
            return multiply_up(v.hi, p.first.hi) <= scaled_floor;
        });
        return {start, stop};
    }
    const auto stop = std::partition_point(after_third, primes.end(), [&](const CandidatePrime& p) {
        return scaled_floor < multiply_up(v.hi, p.repeated.cap);
    });
    const auto start = std::partition_point(after_third, stop, [&](const CandidatePrime& p) {
        return scale <= multiply_down(v.lo, p.repeated.exact.front().lo);
    });
    return {start, stop};
}

void inspect_window(const std::vector<CandidatePrime>& primes, const Prefix& f, int a,
                    Interval anchor, Exponents es, bool first, bool use_inverse, Run& run) {
    const auto v = prefix_bounds(f, anchor, es);
    const Word threshold = f[2]->repeated.value + 1;
    const auto w = inverse_window(v, threshold, first);
    if (use_inverse && w.start >= w.stop) {
        return;
    }
    const auto [begin, end] = use_inverse ? std::pair{at_least(primes, w.start), at_least(primes, w.stop)} :
                                           ordered_window(primes, threshold, v, first);
    const Word large_start = std::max(w.start, static_cast<Word>(run.cache_stop));
    const Word large_width = w.stop > large_start ? w.stop - large_start : 0;
    if (begin == end && large_width == 0) {
        return;
    }
    if (large_width > 128 || end - begin > 16) {
        const int i = split_index(f, es);
        if (i >= 0) {
            ++run.window_splits;
            es[i].tail = false;
            inspect_window(primes, f, a, anchor, es, first, use_inverse, run);
            es[i].tail = true;
            ++es[i].minimum;
            inspect_window(primes, f, a, anchor, es, first, use_inverse, run);
            return;
        }
        if (large_width > 128) {
            ++run.wide;
            print_box("wide", f, a, es, first, w);
            return;
        }
    }
    ++run.windows;
    for (auto i = begin; i < end; ++i) {
        ++run.trial_primes;
        inspect_s(f, a, anchor, es, first, i->repeated.value, *i, run);
    }
    for (Word p = large_start | 1; p < w.stop; p += 2) {
        if (!large_prime_filter(p)) {
            continue;
        }
        ++run.trial_primes;
        inspect_s(f, a, anchor, es, first, p, large_factor(p), run);
    }
}

Run search_low(const std::vector<int>& values, int lo, int hi, bool use_inverse, int cache_stop) {
    Run run{.cache_stop = cache_stop};
    const auto primes = candidates(values, use_inverse);
    const auto anchors = anchor_intervals(scaled(16384, 9*quotient).hi, use_inverse, anchor_start);
    for (std::size_t i = 0; i+2 < primes.size() && primes[i].repeated.value < hi; ++i) {
        if (primes[i].repeated.value < lo) {
            continue;
        }
        const auto first_cap = multiply_up(anchors.back().hi, primes[i].repeated.cap);
        for (std::size_t j = i+1; j+1 < primes.size(); ++j) {
            const auto pair_cap = multiply_up(first_cap, primes[j].repeated.cap);
            const auto next_cap = primes[j+1].repeated.cap;
            if (multiply_up(multiply_up(pair_cap, next_cap), next_cap) <= scaled_floor) {
                break;
            }
            for (std::size_t k = j+1; k < primes.size(); ++k) {
                const auto third_cap = primes[k].repeated.cap;
                if (multiply_up(multiply_up(pair_cap, third_cap), third_cap) <= scaled_floor) {
                    break;
                }
                ++run.prefixes;
                const Prefix factors{&primes[i], &primes[j], &primes[k]};
                constexpr Exponents coarse_prefix{{{2, true}, {2, true}, {2, true}}};
                for (std::size_t a = 0; a < anchors.size(); ++a) {
                    const auto density = prefix_bounds(factors, anchors[a], coarse_prefix);
                    if (multiply_up(density.hi, third_cap) <= scaled_floor) {
                        continue;
                    }
                    if (multiply_down(density.lo, primes[k].first.lo) >= scale) {
                        break;
                    }
                    ++run.anchor_cells;
                    if (density.hi > scale) {
                        inspect_window(primes, factors, anchor_start+a, anchors[a], coarse_prefix, true, use_inverse, run);
                    }
                    if (density.lo < scale) {
                        inspect_window(primes, factors, anchor_start+a, anchors[a], coarse_prefix, false, use_inverse, run);
                    }
                }
            }
        }
    }
    return run;
}

Run search_pair(const std::vector<int>& values, bool use_inverse, int cache_stop) {
    constexpr int p = 4657, q = 4673;
    if (values.size() < 3 || values[0] != p || values[1] != q) {
        throw std::logic_error("missing exceptional prime prefix");
    }
    const mpz_class count_floor = 2 * mpz_class(static_cast<unsigned long>(scale));
    const mpz_class common = valuation_count(3, anchor_start) * valuation_count(q, 2);
    if (common * valuation_count(p, 1) * valuation_count(q, 2) <= count_floor ||
        common * valuation_count(p, 3) * valuation_count(q, 1) <= count_floor) {
        throw std::logic_error("insufficient count floor for the fixed pair");
    }
    Run run{.cache_stop = cache_stop};
    const auto primes = candidates(values, use_inverse);
    const auto anchors = anchor_intervals(scaled(16384, 9*quotient).hi, use_inverse, anchor_start);
    constexpr Exponent q_power{2, true};
    for (const auto p_power : {Exponent{1, false}, Exponent{3, true}}) {
        const bool first_p = p_power.minimum == 1;
        for (std::size_t i = 0; i < anchors.size(); ++i) {
            const auto a = static_cast<int>(i) + anchor_start;
            if (a == 13 || a == 14) {
                continue;
            }
            const auto v = multiply(multiply(anchors[i], factor_bounds(primes[0], p_power)),
                                    factor_bounds(primes[1], q_power));
            Word stop;
            if (v.lo > scale) {
                stop = ceil_div(4*v.lo, v.lo-scale);
            } else if (v.hi < scale) {
                stop = 1 + ceil_div(5*v.hi+scale, scale-v.hi);
            } else {
                throw std::logic_error("prefix density interval contains one");
            }
            if (stop > static_cast<Word>(cache_stop)) {
                throw std::logic_error("fixed-pair prime window leaves the cache");
            }
            const auto end = at_least(primes, stop);
            for (auto r = primes.begin()+2; r < end; ++r) {
                ++run.prefixes;
                const Prefix f{&primes[0], &primes[1], &*r};
                for (const auto r_power : {Exponent{1, false}, Exponent{2, true}}) {
                    if (first_p && r_power.minimum == 1) {
                        continue;
                    }
                    const Exponents exps{p_power, q_power, r_power};
                    const auto density = prefix_bounds(f, anchors[i], exps);
                    if (density.lo < scale/2) {
                        throw std::logic_error("insufficient density for repeated-last inversion");
                    }
                    ++run.anchor_cells;
                    if (!first_p && density.hi > scale) {
                        inspect_window(primes, f, a, anchors[i], exps, true, use_inverse, run);
                    }
                    if (density.lo < scale) {
                        inspect_window(primes, f, a, anchors[i], exps, false, use_inverse, run);
                    }
                }
            }
        }
    }
    return run;
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 4 || argc > 5 || (argc == 5 && std::string(argv[4]) != "fixed-pair")) {
        std::cerr << "usage: inverse START STOP inverse|ordered [fixed-pair]\n";
        return 2;
    }
    const int lo = std::stoi(argv[1]);
    const int hi = std::stoi(argv[2]);
    const std::string route = argv[3];
    const bool fixed_pair = argc == 5;
    const bool lowest_band = lo == lowest_first && hi == lower_first;
    if ((!lowest_band && lo < lower_first) || hi > upper_first || hi <= lo ||
        (fixed_pair && !lowest_band) ||
        (route != "inverse" && route != "ordered")) {
        std::cerr << "invalid search band or route\n";
        return 2;
    }
    const bool new_band = lo < prior_first;
    const int first = lowest_band ? lowest_first : (new_band ? lower_first : prior_first);
    const int cache_stop = fixed_pair ? 2000000 :
        (lowest_band ? 4300000 : (new_band ? 1700000 : 1000003));
    auto eligible = euler_primes(first, cache_stop);
    if (eligible != reciprocity_primes(first, cache_stop)) {
        throw std::logic_error("eligible-prime generators disagree");
    }
    if (new_band) {
        // The quotient-1822 orbit certificate excludes 4691 when 3^7 divides n.
        std::erase(eligible, 4691);
    }
    if (lowest_band && !fixed_pair) {
        // The exceptional (4657,4673) prefix has a separate two-prime search.
        std::erase(eligible, 4673);
    }
    if (!fixed_pair) {
        verify_low_bounds(eligible, cache_stop);
    }
    const auto r = fixed_pair ? search_pair(eligible, route == "inverse", cache_stop) :
        search_low(eligible, lo, hi, route == "inverse", cache_stop);
    std::cout << "done\t" << lo << '\t' << hi << '\t' << r.prefixes << '\t' << r.anchor_cells << '\t'
              << r.window_splits << '\t' << r.windows << '\t' << r.trial_primes << '\t' << r.wide << '\t' << r.cells << '\n';
    return 0;
}
