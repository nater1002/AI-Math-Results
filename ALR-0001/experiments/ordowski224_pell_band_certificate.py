"""Propose a compact Lean certificate for a bounded generalized Pell scan."""

import argparse
from math import isqrt
from pathlib import Path
import sys

from ordowski224_pell_certificate import lean_points, read_seed_block


def denominator_bands(k, stop):
    """Produce adjacent convergents, stopping at the exclusive denominator H."""
    root = isqrt(k)
    if root*root == k:
        raise ValueError('Expected a nonsquare coefficient')
    m, d, digit = 0, 1, root
    p, q, prev_p, prev_q = root, 1, 1, 0
    while q < stop:
        m = d*digit-m
        d = (k-m*m)//d
        digit = (root+m)//d
        next_p, next_q = digit*p+prev_p, digit*q+prev_q
        hi = min(stop, next_q)
        if q < hi:
            norm = p*p-k*q*q
            radius = (abs(norm)*(hi-1)+(k-4)*q)//p
            yield p, q, prev_p, prev_q, hi, radius
        p, q, prev_p, prev_q = next_p, next_q, p, q


def prefixes_for(path, k):
    rows = []
    with path.open() as source:
        for line in source:
            quotient, p, q, cap = map(int, line.split())
            if quotient == k:
                if not 1 < p < q < cap:
                    raise ValueError('Invalid prefix row')
                rows.append((p, q, cap))
    if not rows or len(set(rows)) != len(rows):
        raise ValueError('Missing or duplicate prefix rows for this quotient')
    return rows


def key_modulus(points, start):
    if start <= 0:
        raise ValueError('Expected a positive starting key modulus')
    for modulus in range(start, start+64):
        if len({x % modulus for x, _ in points}) == len(points):
            return modulus
    raise ValueError('No distinct modular keys in the tested range. Increase --key-modulus.')


def generate(block, bits, prefix_table, key_start):
    k, u, v, seeds = read_seed_block(block)
    if bits < 1:
        raise ValueError('Expected a positive height bit limit')
    rows = prefixes_for(prefix_table, k) if prefix_table else []
    hi = 1 << bits
    bands = list(denominator_bands(k, u))
    max_height, fuel = 1, 0
    while max_height < hi:
        max_height *= u
        fuel += 1

    points = []
    for x, y in seeds:
        while y < hi:
            points.append((x, y))
            x, y = u*x+k*v*y, v*x+u*y
    if len(set(points)) != len(points):
        raise ValueError('Duplicate point in proposed orbit scan')
    modulus = key_modulus(points, key_start)
    module = 'Ordowski224PellApplication' if rows else 'Ordowski224PellBands'
    print(f'import {module}\n\nopen Ordowski224 Ordowski224.PellCertificate\n')
    print('namespace GeneratedPell\n')
    print('set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n')
    print('def bands : List Band := [')
    print(',\n'.join('  ⟨'+','.join(map(str, row))+'⟩' for row in bands))
    print(']\n')
    print(f'''def seeds : List Point := {lean_points(seeds)}

def points : List Point := ScanShard {k} {u} {v} seeds {fuel} 1 (2^{bits})

theorem seed_check : CheckBandSeeds {k} {u} {v} bands seeds = true := by decide +kernel

theorem point_count : points.length = {len(points)} := by decide +kernel

theorem points_distinct : points.Nodup :=
  checked_distinct (modulus := {modulus}) (width := {modulus.bit_length()}) (by decide +kernel)

theorem exact_points (z : Point) : z ∈ points ↔
    0 < z.1 ∧ 0 < z.2 ∧ Norm {k} z = 4-{k} ∧ 1 ≤ z.2 ∧ z.2 < 2^{bits} :=
  checked_band_shard_iff (by decide) (by decide) (by decide) (by decide)
    seed_check (by decide +kernel) z

#print axioms seed_check
#print axioms point_count
#print axioms points_distinct
#print axioms exact_points
''')
    if rows:
        print('def prefixes : List Prefix := [')
        print(',\n'.join(f'  ⟨{p},{q},{cap}⟩' for p, q, cap in rows))
        print(']')
        print(f'''
theorem prefix_check : CheckPrefixExclusion prefixes points = true := by decide +kernel

theorem bounded_prefix_exclusion (z : Point) (hz : 0 < z.1 ∧ 0 < z.2 ∧
    Norm {k} z = 4-{k} ∧ 1 ≤ z.2 ∧ z.2 < 2^{bits}) (row : Prefix) (hb : row ∈ prefixes)
    (r : ℕ) (hcap : r ≤ row.cap) (hbase : PrefixBase row z.1) (hr : ThirdSquare row z.1 r) : False :=
  checked_no_third prefix_check ((exact_points z).mpr hz) hb hcap hbase hr

theorem bounded_second_simple_exclusion {{p q r s a c d n cap : ℕ}}
    (hform : n = p^a*q*r^c*s^d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 2 ≤ a) (hc : 2 ≤ c)
    (hrow : (⟨p,q,cap⟩ : Prefix) ∈ prefixes) (hcap : r ≤ cap)
    (hquotient : n^2-1 = {k}*residueCount n*(residueCount n-1))
    (hheight : (2*(residueCount n:ℤ)-1) < 2^{bits}) : False := by
  obtain ⟨hz,hbase,hthird⟩ := second_simple_point (cap := cap)
    hform hp hq hr hs hpq hqr hrs ha hc hquotient hheight
  exact bounded_prefix_exclusion _ hz _ hrow r hcap hbase hthird

#print axioms prefix_check
#print axioms bounded_prefix_exclusion
#print axioms bounded_second_simple_exclusion
''')
    print('end GeneratedPell')
    print(k, u.bit_length(), len(bands), len(seeds), fuel, len(points), len(rows), file=sys.stderr)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('height_bits', type=int)
    parser.add_argument('--prefix-table', type=Path)
    parser.add_argument('--key-modulus', type=int, default=1_000_003, help='initial modular sort key')
    args = parser.parse_args()
    generate(list(map(int, sys.stdin.read().split())), args.height_bits, args.prefix_table, args.key_modulus)
