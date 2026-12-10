# Verification and reproduction

The theorems Ordowski224.five_with_three_reduction and Ordowski224.five_with_three_exclusion cover the two statements at least prime 3. The theorem Ordowski224.five_with_small_anchor_exclusion covers the cutoffs at 5, 7 and 11. Lean checks the modulus-nine identity, all prime-power counts and coprimality, the quotient bounds, monotonicity in the second prime, the six isolated exponents, and one bound covering all exponents at least seven. The axioms reported are propext, Classical.choice and Quot.sound. The last two restrictions in the proof's “Further restrictions” section are written corollaries.

The Python checker uses exact rational windows, and cross-checks the cutoffs by integer multiplication with counts independently computed from valuation slices. For the additional anchors, direct solution of the modular quadratic and the discriminant check agree on the complete residue sets. No candidate integer modulus is enumerated to claim infinite-range coverage. The additional modular experiments reported in the proof are exploratory and play no role in either theorem.

Use Lean 4.36.0, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and Python 3.12. Set MATHLIB_CHECKOUT to the prepared Mathlib checkout and start in this result directory.

~~~bash
set -euo pipefail
repo="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
(cd "$MATHLIB_CHECKOUT" &&
  lake env bash -c 'set -e
    export LEAN_PATH="$2:$LEAN_PATH"
    for module in Ordowski224PellCertificate Ordowski224Corner Ordowski224PrimePower \
      Ordowski224PowerRatio Ordowski224 Ordowski224PairedDensity Ordowski224FiveWithThree Ordowski224FiveAnchors; do
      lean --root="$1/proofs" -DwarningAsError=true -o "$2/$module.olean" "$1/proofs/$module.lean"
    done' bash "$repo" "$tmp")
python3 experiments/ordowski224_five_with_three.py
python3 experiments/ordowski224_five_anchors.py
~~~

[Full proof](PROOF.md) · [Source review](SOURCES.md)
