"""Ordered base bounds for p*q^e*r^f*s^g with e,f,g >= 2."""
import argparse
from bisect import bisect_right
from math import gcd, isqrt, prod, sqrt

from ordowski224 import passes_discriminant, prime_sieve
from ordowski224_first_second_power_bounds import square_unit_count
from ordowski224_first_three_power_bounds import quartic_cap, upper_scales
from ordowski224_first_third_power import third_prime_bound


def sextic_cap(F, H):
    lo, hi = 0, 63*F//(H-F)+1
    while lo+1 < hi:
        q = (lo+hi)//2
        if H*q**6 < F*(q+1)**6:
            lo = q
        else:
            hi = q
    return lo


def q_cells():
    for p in prime_sieve(2047)[1]:
        F = (16*p)**2
        for k in range(145, 413):
            H = k*(p+1)**2
            if H <= F or isqrt(k)**2 == k or not passes_discriminant(p, 1, k):
                continue
            if k*(p+1)**8 <= 256*p**8:
                continue
            cap = sextic_cap(F, H)
            if cap >= p+2:
                yield p, k, cap


def r_cells(first):
    primes = prime_sieve(max(row[2] for row in first)+1)[1]
    for p, k, stop in first:
        for q in primes[bisect_right(primes, p):bisect_right(primes, stop)]:
            if not passes_discriminant(q, 2, k):
                continue
            F, H = (16*p*(q+1))**2, k*((p+1)*q)**2
            cap = max((quartic_cap(f, g) for f, g in upper_scales(q, F, H)), default=0)
            if cap >= q+2:
                yield p, k, q, cap


def checked_endpoint(F, H):
    """Use a floating-point proposal only when both strict endpoints check exactly."""
    ratio = F/(H-F)
    q = int(ratio+sqrt(ratio*(ratio+1)))
    if H*q*q >= F*(q+1)**2:
        q -= 1
    elif H*(q+1)**2 < F*(q+2)**2:
        q += 1
    if H*q*q < F*(q+1)**2 and H*(q+1)**2 >= F*(q+2)**2:
        return q
    return third_prime_bound(F, H, True)


def fourth_prime_cap(p, q, r, k, endpoint):
    F, H = (16*p*(q+1)*(r+1))**2, k*((p+1)*q*r)**2
    if F < H:
        return endpoint(F, H)+2
    if F == H:
        raise ArithmeticError('A nonsquare quotient has a rational square root')
    c, d = 2*q+1, 2*r+1
    C = c+d+1
    z = max(c*d, (4*C*F+F-H-1)//(F-H))
    if F*z*z <= H*(z+C)**2:
        raise ArithmeticError('Joint scale failed to exclude large exponents')
    cap = 0
    for small, large in ((q, r), (r, q)):
        for e, corr in ((2, small+2), (3, 2*small+1)):
            h = small**(e+1)
            while h < z:
                f, g = F*h*h, H*(h+corr)**2
                for u, v in upper_scales(large, f, g):
                    cap = max(cap, endpoint(u, v)+2)
                h *= small*small
    return cap


def s_cells(second, endpoint):
    primes = prime_sieve(max(row[3] for row in second)+1)[1]
    for p, k, q, bound in second:
        for i in range(bisect_right(primes, q), bisect_right(primes, bound)):
            r = primes[i]
            if not passes_discriminant(r, 2, k):
                continue
            cap = fourth_prime_cap(p, q, r, k, endpoint)
            if cap >= r+2:
                yield p, k, q, r, cap, 16*p*(q+1)*(r+1)*(cap+1)


def independent_prefix_replay(eligible):
    from sympy import primerange
    from ordowski224_pell_independent import positive_points

    p_bases = list(map(int, primerange(3, 1014)))
    q_bases = list(map(int, primerange(3, 66542)))
    p_product, q_product = prod(p_bases), prod(q_bases)
    points = prefixes = 0
    for k in sorted(eligible):
        roots = positive_points(k, (1<<3248)-1)
        points += len(roots)
        for x, y in roots:
            if x % 4 != 2 or y % 2 != 1 or x//2 < 3*5**2*7**2*11**2:
                continue
            n, count = x//2, (y+1)//2
            factors = gcd(n, p_product)
            if factors == 1:
                continue
            p = next(t for t in p_bases if factors % t == 0)
            ap = (p+1)//2
            if n % (p*p) == 0 or count % ap:
                continue
            core = n//p
            factors = gcd(core, q_product)
            if factors == 1:
                continue
            q = next(t for t in q_bases if factors % t == 0)
            if q <= p or core % (q*q):
                continue
            remainder = core
            while remainder % q == 0:
                remainder //= q
            power = core//remainder
            b = ap*square_unit_count(q, power)
            F, H = (4*p*power)**2, k*b*b
            if count % b == 0 and F < H and F*(q+3)**4 > H*(q+2)**4:
                prefixes += 1
                print(f'Unresolved prefix K={k}, p={p}, q={q}')
    print(len(eligible), points, prefixes)
    if prefixes:
        raise ArithmeticError('Independent prefix replay retained candidates')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fourth', action='store_true')
    parser.add_argument('--checked-endpoints', action='store_true')
    parser.add_argument('--prefix-table', action='store_true')
    parser.add_argument('--independent-prefix-replay', action='store_true')
    args = parser.parse_args()
    first = list(q_cells())
    second = list(r_cells(first))
    if args.prefix_table:
        for row in sorted((k, p, q, r) for p, k, q, r in second):
            print(*row, sep='\t')
    elif args.independent_prefix_replay:
        independent_prefix_replay({k for p, k, q, r in second})
    else:
        for rows in (first, second):
            print(len(rows), *(max(row[i] for row in rows) for i in range(len(rows[0]))), flush=True)
        if args.fourth:
            endpoint = checked_endpoint if args.checked_endpoints else third_prime_bound
            max_values = [0]*6
            count = 0
            for row in s_cells(second, endpoint):
                count += 1
                for i, value in enumerate(row):
                    max_values[i] = max(max_values[i], value)
            if max_values[4] >= 2**49 or max_values[5] >= 2**97:
                raise ArithmeticError('A claimed fourth-prime or numerator bound was exceeded')
            print(count, *max_values, flush=True)
