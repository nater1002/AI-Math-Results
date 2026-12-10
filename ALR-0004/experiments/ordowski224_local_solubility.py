"""Construct modular witnesses for quotient 1786. No exact counterexamples are claimed."""

import argparse
from math import gcd, lcm, prod

from sympy import factorint, isprime, jacobi_symbol


def residual(n, count):
    return n*n - 1 - 1786*count*(count - 1)


def lift_root(prime, stages, quadratic, linear, constant):
    """Lift with one correction per digit, using a unit linear coefficient."""
    assert quadratic % prime == 0
    inverse = pow(linear, -1, prime)
    value, modulus = 0, 1
    for _ in range(stages):
        current = quadratic*value*value + linear*value + constant
        assert current % modulus == 0
        value += modulus * (-(current // modulus)*inverse % prime)
        modulus *= prime
    assert (quadratic*value*value + linear*value + constant) % modulus == 0
    return value


def crt(residues):
    """Chinese remainder theorem for a list of pairwise coprime moduli."""
    value, modulus = 0, 1
    for new_modulus, new_residue in residues:
        value += modulus*((new_residue - value)*pow(modulus, -1, new_modulus) % new_modulus)
        modulus *= new_modulus
    return value


def target(modulus, fixed, split):
    anchor = prod(p**e for p, e in fixed)
    anchor_count = prod((p + 1)//2 if e == 1 else 92 for p, e in fixed)
    q_classes, counts = [], []
    two_exponent = 0
    for prime, exponent in factorint(modulus).items():
        prime, exponent = int(prime), int(exponent)
        power = prime**exponent
        if prime == 2:
            two_exponent = exponent
            linear = 1786*anchor_count//8
            assert 8*linear == 1786*anchor_count and (anchor*anchor - 1) % 8 == 0
            count = lift_root(2, exponent, -linear*anchor_count, linear, (anchor*anchor - 1)//8)
        elif prime == 3:
            q_classes.append((power, 1))
            difference = anchor*anchor - 243**2
            assert difference % 243 == 0
            lifted = 7 + 27*lift_root(3, exponent, 45350112, 23496616,
                                     3043248 - difference//243)
            count = lifted*pow(anchor_count//92, -1, power) % power
        elif anchor % prime == 0:
            q_classes.append((power, 1))
            seed = {18913: 16210, 18973: 15040}[prime]
            value = residual(anchor, anchor_count*seed)
            assert value % prime == 0
            slope = -1786*anchor_count*(2*anchor_count*seed - 1)
            count = seed + prime*lift_root(prime, exponent, -1786*anchor_count**2*prime,
                                           slope, value//prime)
        else:
            # One of the two signs avoids q = -1 mod prime.
            inverse = pow(anchor, -1, power)
            change_sign = inverse % prime == prime - 1 or (split and prime == 19)
            q_classes.append((power, -inverse if change_sign else inverse))
            count = 0
        counts.append((power, count))
    q_classes.append((2**(two_exponent + 1), 1))
    return crt(q_classes), crt(counts), anchor, anchor_count


def prime_after(bound, residue, modulus):
    assert gcd(residue, modulus) == 1
    candidate = bound + 1 + (residue - bound - 1) % modulus
    while candidate < 2**64:
        if isprime(candidate):
            return candidate
        candidate += modulus
    raise ValueError("This replay uses only the deterministic 64-bit domain of SymPy isprime")


def count_closed(prime, exponent, modulus):
    divisor = 2*(prime + 1)
    correction = 2*prime + 1 if exponent % 2 else prime + 2
    representative = (pow(prime, exponent + 1, divisor*modulus) + correction) % (divisor*modulus)
    assert representative % divisor == 0
    return representative // divisor


def power_and_sum(x, count, modulus):
    """Return x**count and the geometric sum up to degree count-1."""
    if count == 0:
        return 1 % modulus, 0
    factor, total = power_and_sum(x, count // 2, modulus)
    total = total*(1 + factor) % modulus
    factor = factor*factor % modulus
    if count % 2:
        total = (total + factor) % modulus
        factor = factor*x % modulus
    return factor, total


def count_geometric(prime, exponent, modulus):
    units = (prime - 1)//2
    _, total = power_and_sum(prime*prime % modulus, (exponent + 1)//2, modulus)
    return (1 + units*total*(prime if exponent % 2 == 0 else 1)) % modulus


def witness(modulus, rank, bound, repeat_position, fixed=((3, 5),), split=False):
    assert modulus >= 1 and rank >= len(fixed)+2 and len(fixed) <= repeat_position < rank
    if split:
        assert fixed == ((3, 5),)
        modulus = lcm(modulus, 4*9823)
        bound = max(bound, 9823)
    a, count, anchor, anchor_count = target(modulus, fixed, split)
    assert residual(anchor*a, anchor_count*count) % modulus == 0
    divisor = 2*modulus
    assert gcd(a, divisor) == gcd((a + 1)//2, modulus) == 1
    h = (count * pow((a + 1)//2, -1, modulus) - 1) % modulus or modulus
    start = len(fixed)
    simple_position = start if repeat_position != start else start + 1
    factors = list(fixed)
    last = max(bound, fixed[-1][0])
    for position in range(start, rank):
        residue = -1 if position == repeat_position else a if position == simple_position else 1
        last = prime_after(last, residue, divisor)
        factors.append((last, 2*h if position == repeat_position else 1))
    n, count = 1, 1
    for prime, exponent in factors:
        a = count_closed(prime, exponent, modulus)
        assert a == count_geometric(prime, exponent, modulus)
        n = n*pow(prime, exponent, modulus) % modulus
        count = count*a % modulus
    assert residual(n, count) % modulus == 0
    if split:
        assert all(jacobi_symbol(9823, p) == 1 for p, _ in factors)
    return factors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modulus", type=int, nargs="?")
    parser.add_argument("--factors", type=int, default=5)
    parser.add_argument("--bound", type=int, default=755836)
    parser.add_argument("--position", type=int, default=4)
    args = parser.parse_args()
    if args.modulus is not None:
        print(witness(args.modulus, args.factors, args.bound, args.position))
        return
    tests = len(range(1, 401))
    for modulus in range(1, 401):
        for position in range(1, 5):
            witness(modulus, 5, args.bound, position)
    moduli = (2**50, 3**30, 2**15*3**12*7*13*23*61, 7**8*61**3)
    for modulus in moduli:
        for rank in (3, 5, 12):
            witness(modulus, rank, args.bound, rank - 1)
    anchors = ((3, 5), (18913, 1), (18973, 1))
    for modulus in (2**16*3**10, 18913**3, 18973**3, 2160*18913*18973, 18913**2*18973):
        witness(modulus, 5, args.bound, 4, anchors)
    for modulus in (1, 17, 2160):
        witness(modulus, 5, args.bound, 4, split=True)
    print(f"Verified {4*tests + 3*len(moduli) + 8} modular witnesses using two independent square-count formulas.")


if __name__ == "__main__":
    main()
