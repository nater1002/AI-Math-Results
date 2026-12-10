# Verification and reproduction

`proofs/Ordowski224Quotient1786.lean` proves the exact exclusion at 1786, and `proofs/Ordowski224AnchorQuotients.lean` proves the additional quotient exclusions and the cutoff at 9,371. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for the main theorems. Lean independently checks the coverage of every seed and every orbit index. It uses the original finite-set square count for all conclusions about $A(n)$.

Use Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Python 3.12 and SymPy 1.14.0. Set `MATHLIB_CHECKOUT` to an existing checkout with the imported modules built. Run from the result directory. In the private lab use the repository root, whose `proofs/` and `experiments/` have the same paths.

~~~bash
set -euo pipefail
repo="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
(cd "$MATHLIB_CHECKOUT" &&
  lake env bash -c 'set -e
    export LEAN_PATH="$2:$LEAN_PATH"
    for module in Ordowski224Pell Ordowski224PellCertificate Ordowski224Corner \
      Ordowski224PrimePower Ordowski224PellBands Ordowski224PellApplication \
      Ordowski224PellModular Ordowski224PowerRatio Ordowski224 Ordowski224PairedDensity \
      Ordowski224FiveWithThree Ordowski224Quotient1786 Ordowski224AnchorQuotients; do
      lean --root="$1/proofs" -DwarningAsError=true -o "$2/$module.olean" "$1/proofs/$module.lean"
    done' bash "$repo" "$tmp")
python3 experiments/ordowski224_quotient1786_orbits.py
python3 experiments/ordowski224_quotient1822_upper.py
~~~

Across the four quotients the replay checks 112 contiguous bands and 9,500 coefficient values with exact integer arithmetic. The band method and the separate SymPy LMM method agree on 26 seeds. A modular scan checks the complete cycles, with the return verified separately by repeated squaring. The quotient endpoints at 9,371 agree for rational and cross-product comparisons. Lean verifies its own coefficient, periodic and endpoint checks, with no dependency on Python or SymPy.

The second Python script verifies the L2 extension. It checks the quotient and prime bounds, then compares an exponent split using rational product bounds with a direct exponent search using integer cross-products and valuation slices. Both find 43 admissible primes and 6,113 possible tuples after the asymptotic bound, with zero survivors after checking all exponent families. This extension has no Lean certificate yet.

[L3 proof](PROOF.md) · [L2 extension](PROOF-9200.md) · [Sources](SOURCES.md)
