"""Emit a Lean seed and height-shard certificate from one orbit-seed block."""
import argparse
import sys


def lean_points(points):
    return '[' + ', '.join(f'({x},{y})' for x, y in points) + ']'


def read_seed_block(block):
    if len(block) < 4:
        raise ValueError('Expected one complete seed block')
    k, u, v, count = block[:4]
    if k <= 4 or u <= 1 or v <= 0 or u*u-k*v*v != 1:
        raise ValueError('Expected a positive norm-one unit for k > 4')
    if count < 1 or len(block) != 4+2*count:
        raise ValueError('Expected one complete seed block')
    seeds = list(zip(block[4::2], block[5::2]))
    if any(x <= 0 or y <= 0 for x, y in seeds):
        raise ValueError('Expected positive seeds')
    return k, u, v, seeds


def generate(block, lo, hi):
    k, u, v, seeds = read_seed_block(block)
    if not 1 <= lo < hi:
        raise ValueError('Expected a nonempty positive shard')
    fuel, max_height = 0, 1
    while max_height < hi:
        fuel += 1
        max_height *= u
    points = []
    for x, y in seeds:
        for _ in range(fuel):
            if lo <= y < hi:
                points.append((x, y))
            x, y = u*x+k*v*y, v*x+u*y
    print(f'''import Ordowski224PellCertificate

open Ordowski224.PellCertificate

def certificateSeeds : List Point := {lean_points(seeds)}

theorem certificate_seed_check :
    CheckSeeds {k} {u} {v} certificateSeeds = true := by decide +kernel

theorem certificate_points :
    ScanShard {k} {u} {v} certificateSeeds {fuel} {lo} {hi} = {lean_points(points)} := by decide +kernel

theorem certificate_covers (z : Point) (hx : 0 < z.1) (hy : 0 < z.2)
    (hn : Norm {k} z = 4-{k}) (hlo : {lo} ≤ z.2) (hhi : z.2 < {hi}) :
    z ∈ ({lean_points(points)} : List Point) := by
  rw [← certificate_points]
  exact shard_complete (by decide) (by decide) (by decide) (by decide)
    certificate_seed_check (by decide) z hx hy hn hlo hhi

#print axioms certificate_covers
''')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first_y', type=int)
    parser.add_argument('stop_y', type=int)
    args = parser.parse_args()
    generate(list(map(int, sys.stdin.read().split())), args.first_y, args.stop_y)
