"""Generate a height-free Lean certificate for one second-simple quotient."""

import argparse
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

from sympy import primerange

from ordowski224_pell_band_certificate import denominator_bands, prefixes_for
from ordowski224_pell_certificate import lean_points, read_seed_block


def guards(p, q):
    yield '.pSquare', p*p, 0, 0, True
    yield '.qFactor', q, 0, 0, True
    yield '.qCount', q+1, 1, q, True
    for ell in primerange(3, min(q, 73)):
        if ell != p:
            yield f'.noEarlier {ell}', int(ell), 0, 0, False


def within_periods(k, unit, seed, trial_period):
    u, v = unit

    @lru_cache(maxsize=256)
    def evaluate(guard):
        _, m, axis, residue, equal = guard
        start = tuple(value % m for value in seed)
        x, y = start
        a, b, c = u % m, (k*v) % m, v % m
        allowed = []
        for j in range(trial_period):
            if (((x, y)[axis] == residue) == equal):
                allowed.append(j)
            x, y = (a*x+b*y) % m, (c*x+a*y) % m
            if (x, y) == start:
                return j+1, allowed
        return None

    return evaluate


def choose_obstruction(evaluate, conditions):
    restricted = []
    candidates = []
    for guard in conditions:
        result = evaluate(guard)
        if result is None:
            continue
        period, allowed = result
        if not allowed:
            candidates.append((period, 1, [(guard[0], period, [])]))
        elif len(allowed) < period:
            restricted.append((guard[0], period, allowed))
    for (a, n, aa), (b, m, bb) in combinations(restricted, 2):
        g = gcd(n, m)
        aa = sorted({j % g for j in aa})
        bb = sorted({j % g for j in bb})
        if set(aa).isdisjoint(bb):
            candidates.append((n+m, g, [(a,n,aa), (b,m,bb)]))
    return min(candidates, default=None)


def lean_obstruction(witness):
    _, d, cycles = witness
    data = ', '.join(f'({kind},⟨{period},{mask}⟩)' for kind, period, mask in cycles)
    return f'⟨{d},[{data}]⟩'


def make_plans(k, unit, seeds, rows, trial_period):
    entire = third_branches = maximum = states = 0
    plans = []
    for seed in seeds:
        evaluate = within_periods(k, unit, seed, trial_period)
        seed_plans = []
        for p, q, cap in rows:
            local = list(guards(p, q))
            witness = choose_obstruction(evaluate, local)
            if witness is not None:
                entire += 1
                maximum = max(maximum, witness[0])
                states += witness[0]
                seed_plans.append(f'.entire {lean_obstruction(witness)}')
                continue
            if cap == 0:
                raise ArithmeticError(f'Unresolved uncapped row at K={k}, seed={seed}, p={p}, q={q}')
            cases = []
            for r in map(int, primerange(q+1, cap+1)):
                witness = choose_obstruction(evaluate, local+[('.rFactor',r,0,0,True)])
                if witness is None:
                    raise ArithmeticError(f'Unresolved row at K={k}, seed={seed}, p={p}, q={q}, r={r}')
                third_branches += 1
                maximum = max(maximum, witness[0])
                states += witness[0]
                cases.append(f'({r},{lean_obstruction(witness)})')
            seed_plans.append('.byPrime [' + ', '.join(cases) + ']')
        plans.append(seed_plans)
    return plans, (entire, third_branches, maximum, states)


def coarse_rows337():
    bounds = ((3,50), (5,103), (7,254), (11,19), (13,15))
    exceptions = {(3,19):27, (3,31):38, (5,61):76}
    return [(p,int(q),exceptions.get((p,int(q)),0))
            for p, stop in bounds for q in primerange(p+1,stop+1)]


def generate(block, table, trial_period, coarse):
    k, u, v, seeds = read_seed_block(block)
    if coarse and k != 337:
        raise ValueError('The coarse bounds apply only to K=337')
    rows = coarse_rows337() if coarse else prefixes_for(table, k)
    plans, counts = make_plans(k, (u,v), seeds, rows, trial_period)
    bands = list(denominator_bands(k,u))
    print('import Ordowski224PellModular')
    if coarse:
        print('import Ordowski224SecondSimpleWindows')
    print('\nopen Ordowski224 Ordowski224.PellCertificate\n')
    print('namespace GeneratedModular\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
    print('def bands : List Band := [')
    print(',\n'.join('  ⟨'+','.join(map(str, row))+'⟩' for row in bands))
    print(']\n')
    print(f'def seeds : List Point := {lean_points(seeds)}\n')
    row_definition = 'CoarseRows337' if coarse else '[' + ', '.join(f'⟨{p},{q},{cap}⟩' for p,q,cap in rows) + ']'
    print('def rows : List Prefix := ' + row_definition + '\n')
    print('def proofs : List (List RowPlan) := [')
    print(',\n'.join('  [\n    '+',\n    '.join(plan)+'\n  ]' for plan in plans))
    print(']\n')
    print(f'''theorem seed_check : CheckBandSeeds {k} {u} {v} bands seeds = true := by decide +kernel

theorem modular_check : CheckModularTable {k} {u} {v} seeds rows proofs = true := by decide +kernel

theorem unbounded_exclusion {{p q r s a c d n cap : ℕ}}
    (hform : n = p^a*q*r^c*s^d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 2 ≤ a) (hc : 2 ≤ c)
    (hrow : (⟨p,q,cap⟩ : Prefix) ∈ rows) (hcap : cap = 0 ∨ r ≤ cap)
    (hquotient : n^2-1 = {k}*residueCount n*(residueCount n-1)) : False :=
  second_simple_modular_exclusion (by decide) (by decide) (by decide) (by decide)
    (by decide) seed_check modular_check hform hp hq hr hs hpq hqr hrs ha hc hrow hcap hquotient

#print axioms seed_check
#print axioms modular_check
#print axioms unbounded_exclusion
''')
    if coarse:
        print('''theorem coarse_unbounded_exclusion {p q r s a c d n : ℕ}
    (hform : n = p^a*q*r^c*s^d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp2 : p ≠ 2) (hp15 : p < 15) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 2 ≤ a) (hc : 2 ≤ c) (hqcap : q ≤ coarseQ337 p)
    (hrcap : coarseR337 p q = 0 ∨ r ≤ coarseR337 p q)
    (hquotient : n^2-1 = 337*residueCount n*(residueCount n-1)) : False :=
  unbounded_exclusion hform hp hq hr hs hpq hqr hrs ha hc
    (mem_coarse_rows337 hp hp2 hp15 hpq hq hqcap) hrcap hquotient

#print axioms coarse_unbounded_exclusion

theorem quotient337_exclusion {p q r s a c d n : ℕ}
    (hform : n = p^a*q*r^c*s^d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp2 : p ≠ 2) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 2 ≤ a) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hquotient : n^2-1 = 337*residueCount n*(residueCount n-1)) : False := by
  obtain ⟨hlo,hhi,hrhi⟩ :=
    second_simple_337_windows hform hp hq hr hs hp2 hpq hqr hrs ha hc hd hquotient
  exact coarse_unbounded_exclusion hform hp hq hr hs hp2
    (coarse_p_bound337 hp hp2 hpq ha hhi) hpq hqr hrs ha hc
    (coarse_q_bound337 hp hp2 hpq ha hlo hhi)
    (coarse_r_bound337 hr.pos ha hlo hrhi) hquotient

#print axioms quotient337_exclusion
''')
    print('end GeneratedModular')
    print(k,len(seeds),len(rows),len(bands),*counts,sep='\t',file=sys.stderr)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('prefix_table', type=Path, nargs='?')
    parser.add_argument('--coarse-337', action='store_true')
    parser.add_argument('--trial-period', type=int, default=4096)
    args = parser.parse_args()
    if args.trial_period < 1:
        parser.error('Expected a positive cycle-search limit')
    if (args.prefix_table is not None) == args.coarse_337:
        parser.error('Specify either a prefix table or --coarse-337')
    generate(list(map(int, sys.stdin.read().split())), args.prefix_table, args.trial_period, args.coarse_337)
