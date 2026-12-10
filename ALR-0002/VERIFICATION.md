# Verification and replay

The result is the Lean theorem Ordowski224.paired_density_exclusion. A block is either a positive power of a prime at least five or a pair of distinct such primes with one at exponent one and the other at exponent at least two. The pairwise-coprimality condition on block moduli ensures distinct prime factors throughout. The total block weight counts the prime factors. The theorem takes the exact rational error condition and concludes the original failure of divisibility. The proof formalizes the prime-power ratios, product bounds, multiplicativity and square-quotient contradiction. The kernel reports only propext, Classical.choice and Quot.sound. It uses no external enumeration to prove the theorem.

The displayed cutoffs are written corollaries. The Python script evaluates their strict boundary with integer arithmetic and compares two algorithms, one using integer square root and one using bisection. These comparisons verify the displayed example thresholds. No finite enumeration is used to claim full coverage of moduli with five or more primes.

Use Lean 4.36.0 and a built Mathlib checkout at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Set MATHLIB_CHECKOUT to that checkout before running from this result directory. The arithmetic cross-check uses Python 3.12 and its standard library.

~~~bash
set -euo pipefail
repo="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
(cd "$MATHLIB_CHECKOUT" &&
  lake env bash -c 'set -e
    export LEAN_PATH="$2:$LEAN_PATH"
    for module in Ordowski224PellCertificate Ordowski224Corner Ordowski224PrimePower \
      Ordowski224PowerRatio Ordowski224 Ordowski224PairedDensity; do
      lean --root="$1/proofs" -DwarningAsError=true -o "$2/$module.olean" "$1/proofs/$module.lean"
    done' bash "$repo" "$tmp")
python3 experiments/ordowski224_paired_density_cutoffs.py
~~~

[Statement and proof](PROOF.md) · [Source review](SOURCES.md)
