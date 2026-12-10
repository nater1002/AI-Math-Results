# Verification and reproduction

The main theorem is Ordowski224.quotient1786_local_witness. It quantifies over arbitrary positive test moduli, lower prime bounds, and numbers of distinct prime factors at least three. It uses the finite-set definition of A000224 and the Lean Mathlib theorem for primes in reduced residue classes. The existence of actual primes and the number of distinct factors are part of the checked theorem. Only propext, Classical.choice and Quot.sound are reported. The fixed-first-three-primes and split-prime comparisons are written corollaries with independent numerical checks.

Use Lean 4.36.0, Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Python 3.12 and SymPy 1.14.0. The Mathlib checkout must have the modules imported by the proof, including Mathlib.NumberTheory.LSeries.PrimesInAP, built or fetched into its cache. Set MATHLIB_CHECKOUT to the existing checkout and run from this result directory.

~~~bash
set -euo pipefail
repo="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
(cd "$MATHLIB_CHECKOUT" &&
  lake env bash -c 'set -e
    export LEAN_PATH="$2:$LEAN_PATH"
    for module in Ordowski224PellCertificate Ordowski224Corner Ordowski224PrimePower \
      Ordowski224LocalSolubility; do
      lean --root="$1/proofs" -DwarningAsError=true -o "$2/$module.olean" "$1/proofs/$module.lean"
    done' bash "$repo" "$tmp")
python3 experiments/ordowski224_local_solubility.py
python3 experiments/ordowski224_local_solubility.py 2160
~~~

The default replay checks 1,620 modular witnesses and computes every prime-power count by two distinct exact formulas. It verifies primes only within the deterministic 64-bit domain of SymPy isprime. The theorem itself relies on Dirichlet's theorem, with no finite bound on the primes. In the five-factor replay, the usual lower bound is 755,836, so the exact equation is already impossible by the prior global interval bound. The fixed-first-three-primes tests deliberately keep those primes at 3, 18,913 and 18,973 and lift at their prime-power moduli.

[Statement and proof](PROOF.md) · [Source review](SOURCES.md)
