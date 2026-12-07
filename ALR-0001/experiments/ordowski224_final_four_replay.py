"""Independent exact prefix and terminal replay for the final four-prime placements."""
import argparse
from collections import defaultdict
from math import gcd, prod

from sympy import isprime, primerange
from sympy.ntheory.factor_ import perfect_power

from ordowski224_first_second_power_bounds import square_unit_count
from ordowski224_final_four_bounds import quartic_cap
from ordowski224_first_third_power import third_prime_bound
from ordowski224_pell_independent import positive_points


def load_prefixes(path):
    rows = defaultdict(lambda: defaultdict(dict))
    with open(path) as file:
        for line in file:
            k, p, q, cap = map(int, line.split())
            rows[k][p][q] = cap
    return rows


def divide_power(n, p):
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return n, exponent


def third_divisor(remaining, q, cap):
    return next((int(r) for r in primerange(q+1, cap+1) if remaining % int(r) == 0), None)


def replay(mode, table, bits, first_k, stop_k):
    total = [0, 0, 0, 0, 0]
    for k, ranges in sorted(table.items()):
        if not first_k <= k < stop_k:
            continue
        roots = positive_points(k, (1<<bits)-1)
        q_products = {p: prod(qs) for p, qs in ranges.items()}
        count_prefixes = terminal = survivors = 0
        max_trial = 0
        for x, y in roots:
            if x % 4 != 2 or y % 2 != 1 or x//2 < 3**2*5*7**2*11:
                continue
            n, count = x//2, (y+1)//2
            p = next((p for p in ranges if n % (p*p) == 0), None)
            if p is None:
                continue
            core, _ = divide_power(n, p)
            ap = square_unit_count(p, n//core)
            if count % ap:
                continue
            available = gcd(core, q_products[p])
            if available == 1:
                continue
            q = next((q for q in ranges[p] if available % q == 0
                      and (mode == 'second' or core % (q*q) == 0)), None)
            if q is None or (mode == 'second' and core % (q*q) == 0):
                continue
            remaining, _ = divide_power(core, q)
            b = ap*square_unit_count(q, core//remaining)
            if count % b:
                continue
            F, H = (4*(n//remaining))**2, k*b*b
            low, high = q+2, q+3
            if mode == 'third':
                if F <= H or F*low**2 >= H*high**2:
                    continue
                cap = third_prime_bound(H, F, True)
            else:
                if F >= H or F*high**4 <= H*low**4:
                    continue
                cap = quartic_cap(F, H)
            cap = min(cap, ranges[p][q])
            count_prefixes += 1
            max_trial = max(max_trial, cap)
            r = third_divisor(remaining, q, cap)
            if r is None:
                continue
            last, exponent = divide_power(remaining, r)
            if (mode == 'third' and exponent != 1) or (mode != 'third' and exponent < 2):
                continue
            c = b*square_unit_count(r, remaining//last)
            if last <= r or count % c:
                continue
            terminal += 1
            power = perfect_power(last)
            if power:
                s, e = map(int, power)
                if s > r and e >= 2 and isprime(s) and square_unit_count(s, last)*c == count:
                    survivors += 1
        total = [a+b for a, b in zip(total, (1,len(roots),count_prefixes,terminal,survivors))]
        if count_prefixes:
            print(k,len(roots),count_prefixes,max_trial,terminal,survivors,flush=True)
    print('total',*total,flush=True)
    if total[-1]:
        raise ArithmeticError('Independent replay found a survivor')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('second','third','all'))
    parser.add_argument('prefix_table')
    parser.add_argument('bits',type=int)
    parser.add_argument('--first-k',type=int,default=5)
    parser.add_argument('--stop-k',type=int,default=1058)
    args=parser.parse_args()
    replay(args.mode,load_prefixes(args.prefix_table),args.bits,args.first_k,args.stop_k)
