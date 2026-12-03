"""Check p^e*q*r*s with p<q<r<s, e>=2, inside explicit Pell height and quotient bounds."""

import argparse
from collections import Counter
from math import gcd, isqrt, prod

from ordowski224 import prime_power, prime_sieve
from ordowski224_pell import PrimeBlock, orbit_points, pell_points


def second_prime_bound():
    """Check both parity cutoffs for every possible odd p and nonsquare quotient."""
    largest = (0, 0, 0, 0)
    cases = 0
    for p in range(3, 2047, 2):
        f = (16*(p+1))**2
        for k in range(5, 456):
            if isqrt(k)**2 == k or k*(p+1)**8 <= 256*p**8:
                continue
            h = k*p*p
            if f <= h:
                continue
            for parity_start, c in ((2, p+2), (3, 2*p+1)):
                e, power = parity_start, p**(parity_start+1)
                # The next power of this parity multiplies the preceding one by p^2.
                while f*power**2 <= h*(power+c)**2:
                    power *= p*p
                    e += 2
                u, g = f*power**2, h*(power+c)**2
                largest = max(largest, ((6*u-1)//(u-g), p, k, e))
                cases += 1
    # largest[0] is an inclusive bound on q+1.
    return cases, largest


def last_two(product, total, q):
    """Recover the two ordered integers using their product and sum."""
    if total <= 0 or total*total < 4*product:
        return None
    delta = total*total - 4*product
    difference = isqrt(delta)
    if difference*difference != delta or (total-difference) % 2:
        return None
    r, s = (total-difference)//2, (total+difference)//2
    if q < r < s and r*s == product:
        return r, s
    return None


def alternate_last_two(n, a, p, e, q):
    """Compute the repeated prime's count by valuations and bisect the minor root."""
    count = 1 + ((p-1)//2)*sum(p**j for j in range(e-1, -1, -2))
    a2, rem = divmod(a, count*((q+1)//2))
    if rem:
        return None
    t = n//(p**e*q)
    lo, hi = q+1, isqrt(t)
    while lo <= hi:
        r = (lo+hi)//2
        # Sign of (r+1)(t/r+1)-4*a2 decreases on 0<r<=sqrt(t).
        sign = (r+1)*(t+r)-4*a2*r
        if sign == 0:
            return (r, t//r) if t % r == 0 and r < t//r else None
        if sign > 0:
            lo = r+1
        else:
            hi = r-1
    return None


def reconstruct(n, a, primes, p_cap, trial_cap, cross=False, q_cap=None):
    p = primes.first(n, p_cap)
    if p is None or n % (p*p):
        return 'no_repeated_least_prime_in_scope', None
    t, e = n, 0
    while t % p == 0:
        t //= p
        e += 1
    _, count = prime_power(p, e)
    b, remainder = divmod(a, count)
    if remainder:
        return 'prime_power_count_excludes', None
    excess = 8*b-t
    if excess <= 0:
        return 'product_window_excludes', None
    # excess/t = (1+1/q)(1+1/r)(1+1/s)-1 < 4/q for q>=5.
    # Also q^3<t, hence q is strictly less than the bit-length bound below.
    upper = min((4*t-1)//excess, (1 << ((t.bit_length()+2)//3))-1)
    if q_cap is not None:
        upper = min(upper, q_cap)
    if upper <= p:
        return 'product_window_excludes', None
    q = primes.first(t, min(upper, trial_cap))
    if q is None:
        if upper > trial_cap:
            return 'unresolved_q', (p, e, upper)
        return 'no_admissible_q', None
    if q <= p or t % (q*q) == 0:
        return 'incompatible_q', None
    if excess*q <= t:
        return 'product_window_excludes', None
    aq = (q+1)//2
    remaining, rem = divmod(b, aq)
    pair = None if rem else last_two(t//q, 4*remaining-t//q-1, q)
    if cross and pair != alternate_last_two(n, a, p, e, q):
        raise ArithmeticError(f"Disagreement on terminal check for (p,e,q)={(p,e,q)}")
    if pair is None:
        return 'last_two_exclude', None
    return 'integer_survivor', (p, e, q, *pair)


def scan(first_k, stop_k, bits, p_cap, trial_cap, cross, q_cap=None):
    limit = (1 << bits)-1
    primes = PrimeBlock(prime_sieve(max(p_cap, trial_cap)+1)[1])
    stats = Counter(quotients=0, pell_points=0, unresolved_q=0, integer_survivor=0)
    for k in range(first_k, stop_k):
        if isqrt(k)**2 == k:
            continue
        stats['quotients'] += 1
        points = pell_points(k, limit)
        if cross:
            points = list(points)
            independent = orbit_points(k, limit)
            if len(points) != len(independent) or set(points) != independent:
                raise ArithmeticError(f"Disagreement on Pell points for K={k}")
        for x,y in points:
            stats['pell_points'] += 1
            if x % 4 != 2 or y % 2 != 1 or x//2 < 3**2*5*7*11:
                continue
            n, a = x//2, (y+1)//2
            outcome, detail = reconstruct(n, a, primes, p_cap, trial_cap, cross, q_cap)
            stats[outcome] += 1
            if detail is not None:
                # Hex output preserves exact coordinates if a witness is too large for decimal formatting.
                print(f"{outcome} k={k} x={x:#x} y={y:#x} "
                      f"parameters={' '.join(hex(v) for v in detail)}", flush=True)
    return stats


def relaxed_scan(first_k, stop_k, bits, p_cap, q_cap):
    """Independently use every bounded divisor pair, including nonminimal prefixes."""
    from sympy import primerange
    from ordowski224_pell_independent import positive_points

    primes = list(map(int, primerange(3, max(p_cap, q_cap)+1)))
    p_primes = [p for p in primes if p <= p_cap]
    p_product = prod(p*p for p in p_primes)
    q_blocks = [(block, prod(block)) for start in range(0, len(primes), 256)
                if (block := primes[start:start+256])[0] <= q_cap]
    stats = Counter(quotients=0, pell_points=0, prefixes=0, terminal_checks=0)
    for k in range(first_k, stop_k):
        if isqrt(k)**2 == k:
            continue
        stats['quotients'] += 1
        for x, y in positive_points(k, (1 << bits)-1):
            stats['pell_points'] += 1
            if x % 4 != 2 or y % 2 != 1 or x//2 < 3**2*5*7*11:
                continue
            n, a = x//2, (y+1)//2
            common = gcd(n, p_product)
            if common < 9:
                continue
            for p in p_primes:
                if common % (p*p):
                    continue
                t, e = n, 0
                while t % p == 0:
                    t //= p
                    e += 1
                count = 1 + (p-1)//2 * sum(p**j for j in range(e-1, -1, -2))
                b, rem = divmod(a, count)
                if rem or 8*b <= t:
                    continue
                # Retain all q with q^3<t and 8*b/t < (1+1/q)^3.
                lo, hi = p, q_cap+1
                while lo+1 < hi:
                    mid = (lo+hi)//2
                    if mid**3 < t and 8*b*mid**3 < t*(mid+1)**3:
                        lo = mid
                    else:
                        hi = mid
                for block, block_product in q_blocks:
                    if block[0] > lo:
                        break
                    common_q = gcd(t, block_product)
                    if common_q == 1:
                        continue
                    for q in block:
                        if not p < q <= lo or common_q % q:
                            continue
                        stats['prefixes'] += 1
                        if t % (q*q) or b % ((q+1)//2):
                            continue
                        stats['terminal_checks'] += 1
                        if alternate_last_two(n, a, p, e, q):
                            raise ArithmeticError(f'Unresolved relaxed prefix K={k}, p={p}, e={e}, q={q}, n={n:#x}')
    return stats


def self_check():
    small = PrimeBlock(prime_sieve(130)[1])
    for p,q,r,s in [(3,5,7,11), (5,7,11,13), (7,101,103,107)]:
        for e in range(2, 8):
            n = p**e*q*r*s
            count = len({x*x % (p**e) for x in range(p**e)})
            a = count*((q+1)//2)*((r+1)//2)*((s+1)//2)
            outcome = reconstruct(n, a, small, 127, 127, cross=True)
            if outcome != ('integer_survivor', (p,e,q,r,s)):
                raise ArithmeticError(f"Positive control failed: {outcome}")
            if reconstruct(n, a, small, 127, q-1)[0] != 'unresolved_q':
                raise ArithmeticError("Trial-cap control failed")
    print("Synthetic positive recoveries and incomplete trial ranges passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-check', action='store_true')
    parser.add_argument('--check-bounds', action='store_true')
    parser.add_argument('--relaxed-prefixes', action='store_true')
    parser.add_argument('--first-k', type=int, default=5)
    parser.add_argument('--stop-k', type=int, default=456)
    parser.add_argument('--bits', type=int, default=512)
    parser.add_argument('--p-cap', type=int, default=2046, help='Inclusive bound defining the p domain')
    parser.add_argument('--q-cap', type=int, help='Optional inclusive, theorem-backed bound defining the q domain')
    parser.add_argument('--trial-cap', type=int, default=131072, help='Inclusive search budget for q')
    parser.add_argument('--cross-check', action='store_true')
    args = parser.parse_args()
    if args.self_check:
        self_check()
        return
    if args.check_bounds:
        cases, (upper, p, k, e) = second_prime_bound()
        print(f"parity branches = {cases}")
        print(f"largest inclusive q+1 bound = {upper} (p={p}, K={k}, e={e})")
        return
    if args.bits < 1 or not 5 <= args.first_k < args.stop_k or min(args.p_cap,args.trial_cap) < 3:
        parser.error("Expected positive height, a nonempty interval of K>=5, and prime caps >=3")
    if args.q_cap is not None and args.q_cap < 5:
        parser.error("q-cap must be at least five")
    if args.relaxed_prefixes:
        if args.q_cap is None:
            parser.error('--relaxed-prefixes requires a theorem-backed --q-cap')
        counts = relaxed_scan(args.first_k, args.stop_k, args.bits, args.p_cap, args.q_cap)
        for key, value in sorted(counts.items()):
            print(f"{key} = {value}")
        print("unresolved_prefixes = 0")
        return
    print(f"odd n=p^e*q*r*s, e>=2, p<q<r<s, p<={args.p_cap}, "
          f"nonsquare K in [{args.first_k},{args.stop_k}), 0<2A(n)-1<2^{args.bits}, "
          f"q bound={args.q_cap}, q trial cap={args.trial_cap}, cross_check={args.cross_check}", flush=True)
    counts = scan(args.first_k,args.stop_k,args.bits,args.p_cap,args.trial_cap,args.cross_check,args.q_cap)
    for key,value in sorted(counts.items()):
        print(f"{key} = {value}")


if __name__ == '__main__':
    main()
