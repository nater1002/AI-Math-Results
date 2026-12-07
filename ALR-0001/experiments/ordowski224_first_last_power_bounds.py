"""Exact prefix bounds for p^e*q*r*s^f with ordered primes and e,f >= 2."""

import argparse
from bisect import bisect_right
from collections import Counter
from math import gcd, isqrt, prod

from ordowski224 import passes_discriminant, prime_sieve
from ordowski224_first_second_power_bounds import least_eligible, square_unit_count
from ordowski224_first_third_power import third_prime_bound


def first_cells():
    for p in prime_sieve(2047)[1]:
        F = (16*(p+1))**2
        for k in range(5,456):
            H = k*p*p
            if F <= H or isqrt(k)**2 == k or not passes_discriminant(p,2,k):
                continue
            if k*(p+1)**8 <= 256*p**8:
                continue
            for parity,c in ((2,p+2),(3,2*p+1)):
                h = least_eligible(p,parity,c,F,H)
                f,g = F*h*h,H*(h+c)**2
                q_cap = (4*f-1)//(f-g)-1
                if q_cap >= p+2:
                    yield p,k,parity,c,q_cap


def center_floor(F,H,radical_free):
    """Inclusive upper bound from F*(r/(r+1))^2 < H < F."""
    if not radical_free:
        return (H+isqrt(F*H))//(F-H)
    lo,hi=0,(2*F+F-H-1)//(F-H)
    while lo+1<hi:
        r=(lo+hi)//2
        if F*r*r < H*(r+1)**2:
            lo=r
        else:
            hi=r
    return lo


def last_bound(F,H,r,radical_free):
    """Inclusive bound on s when S^2 = (F/H)*K*(r/(r+1))^2 < K."""
    f,h = F*r*r,H*(r+1)**2
    if f >= h:
        raise ArithmeticError("Invalid last-prime window")
    return third_prime_bound(f,h,radical_free)+2


def largest_two_caps(F,H,repeated,parity,c,least_third,radical_free):
    """Use T^2>K and (T*r/(r+1))^2<K to bound both final bases."""
    h = least_eligible(repeated,parity,c,F,H)
    r_cap = center_floor(F*h*h,H*(h+c)**2,radical_free)
    if r_cap < least_third:
        return r_cap,0,0
    start_of_above = center_floor(F,H,radical_free)+1
    under = min(r_cap,start_of_above-1)
    s_cap = last_bound(F,H,under,radical_free) if under >= least_third else 0
    above = max(least_third,start_of_above)
    fixed = 0
    if above <= r_cap:
        while F*(h*above)**2 < H*((h+c)*(above+1))**2:
            f,g = F*h*h,H*(h+c)**2
            upper = min(r_cap,center_floor(f,g,radical_free))
            if upper >= above:
                fixed += 1
                s_cap = max(s_cap,last_bound(f,g,upper,radical_free))
            h *= repeated*repeated
    return r_cap,s_cap,fixed


def bound_cells(radical_free):
    rows = list(first_cells())
    primes = prime_sieve(max(row[-1] for row in rows)+1)[1]
    counts = Counter()
    for p,k,parity,c,cap in rows:
        for q in primes[bisect_right(primes,p):bisect_right(primes,cap)]:
            if (q+1)//2 % p == 0 or not passes_discriminant(q,1,k):
                continue
            F,H = (16*(p+1)*q)**2,k*(p*(q+1))**2
            if F <= H:
                continue
            r_cap,s_cap,fixed=largest_two_caps(F,H,p,parity,c,q+2,radical_free)
            if r_cap < q+2:
                continue
            counts['third-prime cells'] += 1
            counts['fixed powers'] += fixed
            if s_cap >= q+4:
                yield p,q,r_cap,s_cap,16*(p+1)*(s_cap+1)*q*r_cap
    for key,value in sorted(counts.items()):
        print(f'{key} = {value}')


def independent_prefix_replay():
    from sympy import primerange
    from ordowski224_pell_independent import positive_points

    p_primes=list(map(int,primerange(3,2047)))
    q_primes=list(map(int,primerange(3,334788)))
    p_product,q_product=prod(p_primes),prod(q_primes)
    quotients=points=prefixes=0
    for k in range(5,456):
        if isqrt(k)**2 == k:
            continue
        quotients+=1
        orbit=positive_points(k,(1<<1387)-1)
        points+=len(orbit)
        for x,y in orbit:
            if x % 4 != 2 or y % 2 == 0 or x//2 < 3**2*5*7*11**2:
                continue
            n,count=x//2,(y+1)//2
            p_divisors=gcd(n,p_product)
            if p_divisors==1:
                continue
            p=next(t for t in p_primes if p_divisors % t == 0)
            if n % (p*p):
                continue
            core=n
            while core % p == 0:
                core//=p
            power=n//core
            ap=square_unit_count(p,power)
            if count % ap:
                continue
            q_divisors=gcd(core,q_product)
            if q_divisors==1:
                continue
            q=next(t for t in q_primes if q_divisors % t == 0)
            if q <= p or core % (q*q) == 0:
                continue
            b=ap*((q+1)//2)
            F,H=(4*power*q)**2,k*b*b
            if count % b == 0 and H < F and F*(q+2)**2 < H*(q+3)**2:
                prefixes+=1
                print(f'Unresolved Python prefix K={k}, p={p}, q={q}')
    print(quotients,points,prefixes)
    if prefixes:
        raise ArithmeticError("Independent prefix replay retained candidates")


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--radical-free',action='store_true')
    parser.add_argument('--independent-prefix-replay',action='store_true')
    args=parser.parse_args()
    if args.independent_prefix_replay:
        independent_prefix_replay()
    else:
        rows = list(bound_cells(args.radical_free))
        maxima=tuple(max(row[i] for row in rows) for i in range(5))
        if maxima[1] > 334787 or any(value>=2**exp for value,exp in zip(maxima,(9,19,35,69,130))):
            raise ArithmeticError("A claimed bound was exceeded")
        print('cells =',len(rows))
        print('maxima =',*maxima)
