# Verification and reproduction

`Ordowski224.prime_power_counts_excluded` is stated using `residueCount`, the cardinality of the image of squaring on `ZMod n`. Its hypotheses are $n>1$, $n$ odd, $n$ composite, and that at least one of the two consecutive counts is a prime power. Its conclusion is the negation of the original divisibility. Lean verifies the reduction, including the existence of the alignment, the uniform density and finite bounds, completeness of the divisor-pair search, and every finite exclusion. `#print axioms` reports `propext`, `Classical.choice` and `Quot.sound` for the main theorem and for coverage of all parameters. All seven `CheckCountShard` statements are evaluated in the kernel.

Use Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and Python 3.12 with the standard library. The Mathlib checkout must have the proof modules' imports available. Set `MATHLIB_CHECKOUT` to that checkout and run from this result directory. In the private lab use the repository root, whose `proofs/` and `experiments/` have the same paths.

~~~bash
set -euo pipefail
repo="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
(cd "$MATHLIB_CHECKOUT" &&
  lake env bash -c 'set -e
    export LEAN_PATH="$2:$LEAN_PATH"
    for module in Ordowski224PellCertificate Ordowski224Corner Ordowski224PrimePower \
      Ordowski224PowerRatio Ordowski224 Ordowski224PairedDensity Ordowski224AlignedDivisors \
      Ordowski224CountDensity Ordowski224PrimePowerCounts Ordowski224CountCertificate \
      Ordowski224PrimePowerCountsComplete; do
      lean --root="$1/proofs" -DwarningAsError=true -o "$2/$module.olean" "$1/proofs/$module.lean"
    done' bash "$repo" "$tmp")
python3 experiments/ordowski224_prime_power_counts.py
~~~

Expected independent replay output.

~~~text
2,106 candidate (n,A) pairs from both generators
0 pairs match the true square count, zero counterexamples
[]
~~~

The replay compares divisor-pair generation with a search through all prime powers up to 48,397 and direct divisibility of $n^2-1$. Both use exact integer arithmetic. They share the filters for the reconstructed row. Two formulas for the square count are checked for every distinct row. The Lean proof independently derives the bounds from the hypotheses and does not read the Python output.

[Statement and proof](PROOF.md) · [Sources](SOURCES.md)
