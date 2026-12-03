"""Independent necessary residue checks for reconstructing the last two prime factors."""

from functools import cache
from math import isqrt


@cache
def local_masks(ell):
    """(r^e*s, A(r^e)*(s+1)) pairs in F_ell; include zero and repeated residues."""
    masks = [0] * (ell*ell)
    half = (ell+1)//2
    for r in range(ell):
        counts = [1, (r+1)*half % ell]
        power = r
        for e in range(2, 26):
            a = (counts[-2] + (r-1)*half*power) % ell
            counts.append(a)
            power = power*r % ell
            for s in range(ell):
                masks[(power*s % ell)*ell + a*(s+1) % ell] |= 1 << e
    return masks


def second_possible(n, a, p, q):
    t = n//p
    units = []
    while t % q == 0:
        t //= q
        units.append(q**len(units))
    aq = 1 + ((q-1)//2)*sum(units[::-2])
    residual, rem = divmod(a, ((p+1)//2)*aq)
    if rem:
        return False
    # r + t/r is strictly decreasing for 0 < r <= sqrt(t).
    lo, hi = q+1, isqrt(t)
    target = 4*residual-t-1
    while lo <= hi:
        mid = (lo+hi)//2
        sign = mid*mid+t-target*mid
        if sign == 0:
            return t % mid == 0 and mid < t//mid
        if sign > 0:
            lo = mid+1
        else:
            hi = mid-1
    return False


def third_possible(n, a, p, q):
    t = n//(p*q)
    residual, rem = divmod(2*a, ((p+1)//2)*((q+1)//2))
    if rem:
        return False
    exponents = sum(1 << e for e in range(2, 26) if (q+2)**(e+1) < t)
    for ell in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127):
        if not exponents:
            return False
        exponents &= local_masks(ell)[(t % ell)*ell + residual % ell]
    return bool(exponents)
