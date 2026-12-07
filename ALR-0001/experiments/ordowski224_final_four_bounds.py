"""Exact finite prime-base bounds for the remaining four-prime Ordowski placements.

second and third denote the sole first-power prime. all denotes four repeats.
"""
import argparse
from functools import partial
from math import isqrt
from bisect import bisect_right
from sympy import isprime
from ordowski224 import prime_sieve,passes_discriminant
from ordowski224_first_three_power_bounds import quartic_cap
from ordowski224_largest_three_power_bounds import sextic_cap
from ordowski224_first_third_power import third_prime_bound

def tails(F,H,bases,below):
    if F==H: raise ArithmeticError("rational square quotient")
    if F<H:
        if below: yield F,H
        return
    if not bases:
        if not below: yield F,H
        return
    if len(bases)==1:
        t=bases[0]
        for e,c in ((2,t+2),(3,2*t+1)):
            h=t**(e+1)
            if below:
                if F*h*h>=H*(h+c)**2: continue
                while F*(h*t*t)**2<H*(h*t*t+c)**2:
                    h*=t*t
            else:
                while F*h*h<H*(h+c)**2:
                    h*=t*t
            yield F*h*h,H*(h+c)**2
        return
    C, Z = joint_cut(F, H, bases)
    if not below:
        f,g=F*Z*Z,H*(Z+C)**2
        if f<=g: raise ArithmeticError("invalid threshold")
        yield f,g

    for f, g, other in small_scales(F, H, bases, Z):
        yield from tails(f, g, other, below)

def make_first(mode, endpoint):
    all_repeat=mode=='all'
    p_stop=4095 if all_repeat else 2047
    stop_k=1058 if all_repeat else 656
    for p in prime_sieve(p_stop)[1]:
        F=(16*(p+1))**2
        for k in range(257 if all_repeat else 5,stop_k):
            H=k*p*p
            if isqrt(k)**2==k or k*(p+1)**8<=256*p**8 or not passes_discriminant(p,2,k): continue
            if all_repeat:
                cap=max((sextic_cap(f,g) for f,g in tails(F,H,(p,),True)),default=0)
            else:
                cap=max(
                    max((endpoint(f,g) for f,g in tails(F,H,(p,),True)),default=0),
                    max((endpoint(g,f) for f,g in tails(F,H,(p,),False)),default=0))
            if cap>=p+2: yield k,p,cap

def make_second(mode, first, endpoint):
    primes=prime_sieve(max(t[2] for t in first)+1)[1]
    for k,p,maxq in first:
        for q in primes[bisect_right(primes,p):bisect_right(primes,maxq)]:
            if not passes_discriminant(q,1 if mode=='second' else 2,k): continue
            if mode=='second':
                if (q+1)//2 % p == 0: continue
                F,H=(16*(p+1)*q)**2,k*(p*(q+1))**2
                bound=max((quartic_cap(f,g) for f,g in tails(F,H,(p,),True)),default=0)
            else:
                F,H=(16*(p+1)*(q+1))**2,k*(p*q)**2
                if mode=='third':
                    bound=max((endpoint(g,f) for f,g in tails(F,H,(p,q),False)),default=0)
                else:
                    bound=max((quartic_cap(f,g) for f,g in tails(F,H,(p,q),True)),default=0)
            if bound>=q+2: yield k,p,q,bound

def joint_cut(F,H,bases):
    c=(2**len(bases)-1)*(2*max(bases)+1)
    z=(4*c*F+F-H-1)//(F-H)
    if F*z*z<=H*(z+c)**2: raise ArithmeticError('threshold')
    return c, z

def small_scales(F,H,bases,stop):
    for i,t in enumerate(bases):
        other=bases[:i]+bases[i+1:]
        for e,c in ((2,t+2),(3,2*t+1)):
            h=t**(e+1)
            while h<stop:
                yield F*h*h,H*(h+c)**2,other
                h*=t*t

def math_s_cap(mode,F,H,bases,lo,hi,k,endpoint):
    if F==H: raise ArithmeticError('nonsquare')
    if mode=='third' and F<H: return 0
    if mode!='third' and F>H:
        if not bases: return 0
        return max((math_s_cap(mode,f,g,other,lo,hi,k,endpoint)
                    for f,g,other in small_scales(F,H,bases,joint_cut(F,H,bases)[1])),default=0)
    if mode=='third':
        center=endpoint(H,F)
        under=min(hi,center)
        cap=endpoint(F*under**2,H*(under+1)**2)+2 if under>=lo else 0
        lower=max(lo,center+1)
        if lower<=hi and bases:
            _, cut=joint_cut(F*lower**2,H*(lower+1)**2,bases)
            for f,g,other in small_scales(F,H,bases,cut):
                cap=max(cap,math_s_cap(mode,f,g,other,lower,hi,k,endpoint))
        return cap
    center=endpoint(F,H)
    upper=max(lo,center+1)
    cap=endpoint(F*(upper+1)**2,H*upper**2)+2 if upper<=hi else 0
    for r in range(max(lo,center-1),min(hi,center)+1):
        if not isprime(r) or not passes_discriminant(r,2,k): continue
        for f,g in tails(F*(r+1)**2,H*r*r,(*bases,r),True):
            cap=max(cap,endpoint(f,g)+2)
    lower=min(hi,center-2)
    if lower>=lo and bases:
        _, cut=joint_cut(F*(lower+3)**2,H*(lower+2)**2,bases)
        for f,g,other in small_scales(F,H,bases,cut):
            cap=max(cap,math_s_cap(mode,f,g,other,lo,lower,k,endpoint))
    return cap

def fourth(mode,rows,endpoint):
    for k,p,q,r in rows:
        if mode=='second':
            F,H=(16*(p+1)*q)**2,k*(p*(q+1))**2
            bases=(p,)
        else:
            F,H=(16*(p+1)*(q+1))**2,k*(p*q)**2
            bases=(p,q)
        s=math_s_cap(mode,F,H,bases,q+2,r,k,endpoint)
        if s>=q+4:
            numerator=16*(p+1)*(q if mode=='second' else q+1)*(r if mode=='third' else r+1)*(s+1)
            yield k,p,q,r,s,numerator


def bound_rows(mode, radical_free):
    endpoint = partial(third_prime_bound, radical_free=radical_free)
    first = list(make_first(mode, endpoint))
    second = list(make_second(mode, first, endpoint))
    final = list(fourth(mode, second, endpoint))
    return first, second, final


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('second', 'third', 'all'))
    parser.add_argument('--radical-free', action='store_true')
    parser.add_argument('--prefix-table', action='store_true')
    parser.add_argument('--bounds-table', action='store_true')
    args = parser.parse_args()
    first, second, final = bound_rows(args.mode, args.radical_free)
    if args.prefix_table or args.bounds_table:
        for row in sorted(final):
            print(*(row if args.bounds_table else row[:4]), sep='\t')
    else:
        for rows in (first, second, final):
            print(len(rows), len({row[0] for row in rows}),
                  *(max(row[i] for row in rows) for i in range(len(rows[0]))))
