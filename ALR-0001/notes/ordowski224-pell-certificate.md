# Lean verification of generalized Pell height shards

The [checker](../proofs/Ordowski224PellCertificate.lean) handles positive integer pairs with $x^2-Ky^2=4-K$ for $K>4$. It takes a positive norm-one unit $(u,v)$ with $u>1$, a proposed finite seed list, and a half-open height interval. The unit need not be fundamental. Mathlib's [Pell theory](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Pell.html) classifies norm-one solutions. The construction here verifies the negative norm equation used by the Ordowski searches.

The inverse step preserves the norm, its second coordinate stays positive, and when its first coordinate is positive its second coordinate strictly decreases. Strong induction proves that every positive solution comes from a seed with nonpositive inverse first coordinate. Such a seed has $0<y<u$ and $0<x<Ku$. For each integer $y$ in this interval a candidate first coordinate is uniquely determined by an exact integer square root. The seed checker scans those values in Lean and checks both inclusion in the proposed seed list and the validity of every proposed seed.

The forward recurrence preserves positivity and the norm. The second coordinate after $j$ steps is at least $u^j$. Thus a bound $\mathrm{hi}\le u^{\mathrm{fuel}}$ verifies that the finite scan contains all points in $[\mathrm{lo},\mathrm{hi})$. Lean proves the membership characterization for the forward scan. A separate theorem turns a checked Boolean predicate over every returned point into a universal exclusion for the shard. The sample at $K=5$ certifies two adjacent height shards, and checks a modular exclusion in the first shard. The generated sample independently checks the list for the second shard. Proofs use the kernel and standard axioms. They contain no external proof imports, although an external program may propose the data.

The seed scan is linear in $u$. For many large coefficients in the published Pell computations, even the fundamental unit makes this scan impractical. A production certificate should replace that scan with an independently checked compact seed certificate. One route is a sequence of unimodular denominator bands and verified integer ranges for the second coordinate in each band. The existing [band lemmas](../proofs/Ordowski224Pell.lean) establish the lattice and discriminant identities. Completeness of the full published Pell classification is still proved in writing and checked by the external enumerators.

## Replay

Run from the repository or the public result directory with the Mathlib and SymPy versions in the verification guide. Set $MATHLIB_CHECKOUT to the Mathlib directory. In the private laboratory activate its environment first. Compile the project's wrapper over the original square-count definition before checking the prime-power formulas.

~~~bash
set -euo pipefail
root="$PWD"
temp=$(mktemp -d)
(cd "$MATHLIB_CHECKOUT" &&
  lake env lean --root="$root/proofs" -DwarningAsError=true \
    -o "$temp/Ordowski224PellCertificate.olean" "$root/proofs/Ordowski224PellCertificate.lean" &&
  lake env lean --root="$root/proofs" -DwarningAsError=true \
    -o "$temp/Ordowski224Corner.olean" "$root/proofs/Ordowski224Corner.lean")
python3 experiments/ordowski224_first_third_power.py --first-k 5 --stop-k 6 --orbit-seeds \
  | python3 experiments/ordowski224_pell_certificate.py 305 5474 > "$temp/GeneratedPell.lean"
(cd "$MATHLIB_CHECKOUT" &&
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
    lean -DwarningAsError=true "$1/GeneratedPell.lean"
    lean -DwarningAsError=true "$2/proofs/Ordowski224PrimePower.lean"' bash "$temp" "$root")
~~~

The prime-power file verifies the recurrence and formula for the same original finite set as OEIS/224. It uses the standard odd prime-power unit cyclicity theorem in Mathlib and the unit/nonunit partition, an approach also used in [Left to Solve PR #9720](https://github.com/lefttosolve2/open-math-agents/pull/9720). On a lean cache with only the previous modules, fetch the `Mathlib.RingTheory.ZMod.UnitsCyclic` cache module in the pinned Mathlib checkout.

The [compact band certificate](ordowski224-pell-bands.md) now implements this seed replacement and checks four full-height quotient jobs from the classification.
