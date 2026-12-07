"""First three prime bounds for p^e*q^f*r^g*s, with e,f,g >= 2."""

import argparse
from bisect import bisect_right
from math import isqrt

from ordowski224 import passes_discriminant, prime_sieve
from ordowski224_first_third_power import third_prime_bound


def quartic_cap(f, g):
    """Largest q with g*q^4 < f*(q+1)^4 when 0 < f < g."""
    low, high = 0, 15*f//(g-f)+1
    while low+1 < high:
        q = (low+high)//2
        if g*q**4 < f*(q+1)**4:
            low = q
        else:
            high = q
    return low


def upper_scales(p, F, H):
    """Upper squared scales below K, represented as integer pairs with ratio below one."""
    if F < H:
        yield F, H
        return
    if F == H:
        raise ArithmeticError('A nonsquare quotient has a rational square root')
    for e, c in ((2, p+2), (3, 2*p+1)):
        h = p**(e+1)
        if F*h*h >= H*(h+c)**2:
            continue
        step = p*p
        while F*(h*step)**2 < H*(h*step+c)**2:
            h *= step
        yield F*h*h, H*(h+c)**2


def second_prime_caps():
    for p in prime_sieve(2047)[1]:
        F = (16*(p+1))**2
        for k in range(5, 856):
            if isqrt(k)**2 == k or not passes_discriminant(p, 2, k):
                continue
            if k*(p+1)**8 <= 256*p**8:
                continue
            H = k*p*p
            cap = max((quartic_cap(f, g) for f, g in upper_scales(p, F, H)), default=0)
            if cap >= p+2:
                yield p, k, cap


def third_prime_cap(p, q, k, radical_free):
    F, H = (16*(p+1)*(q+1))**2, k*(p*q)**2
    if F < H:
        return third_prime_bound(F, H, radical_free)
    if F == H:
        raise ArithmeticError('A nonsquare quotient has a rational square root')
    c, d = 2*p+1, 2*q+1
    C = c+d+1
    z = max(c*d, (4*C*F+F-H-1)//(F-H))
    if F*z*z <= H*(z+C)**2:
        raise ArithmeticError('Joint scale failed to exclude large exponents')

    cap = 0
    for small, large in ((p, q), (q, p)):
        for e, correction in ((2, small+2), (3, 2*small+1)):
            power = small**(e+1)
            while power < z:
                f, g = F*power*power, H*(power+correction)**2
                for u, v in upper_scales(large, f, g):
                    cap = max(cap, third_prime_bound(u, v, radical_free))
                power *= small*small
    return cap


def third_prime_caps(rows, radical_free):
    primes = prime_sieve(max(row[2] for row in rows)+1)[1]
    for p, k, stop in rows:
        for q in primes[bisect_right(primes, p):bisect_right(primes, stop)]:
            if passes_discriminant(q, 2, k):
                cap = third_prime_cap(p, q, k, radical_free)
                if cap >= q+2:
                    yield p, k, q, cap


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--third', action='store_true')
    parser.add_argument('--radical-free', action='store_true')
    parser.add_argument('--prefix-table', action='store_true', help='write sorted K,p,q,r-cap rows')
    args = parser.parse_args()
    cells = list(second_prime_caps())
    if args.prefix_table:
        for row in sorted((k, p, q, r) for p, k, q, r in third_prime_caps(cells, args.radical_free)):
            print(*row, sep='\t')
    else:
        print('cells =', len(cells))
        print('maxima =', *(max(row[i] for row in cells) for i in range(3)))
        if args.third:
            thirds = list(third_prime_caps(cells, args.radical_free))
            print('third-prime cells =', len(thirds))
            print('third-prime maxima =', *(max(row[i] for row in thirds) for i in range(4)))
