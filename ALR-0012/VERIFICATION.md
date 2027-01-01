# Reproduction and verification

Lean v4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The included five Lean source files are a self-contained proof bundle relative to Mathlib. The first three are unchanged, already-public prerequisites from ALR-0005. The CRT finite product lemma is isolated in the new first-variation module; there is no imported private research chain.

Run from an existing checkout of that pinned Mathlib using an absolute path to this result's `proofs` directory:

```sh
lake exe cache get Mathlib.Tactic Mathlib.Data.ZMod.Basic Mathlib.Algebra.Field.ZMod Mathlib.Data.Finset.Prod Mathlib.RingTheory.ZMod.UnitsCyclic Mathlib.Data.Nat.Sqrt Mathlib.Data.Nat.GCD.BigOperators
proofs=/absolute/path/to/ALR-0012/proofs
out=$(mktemp -d)
lake env bash -c 'set -e
  export LEAN_PATH="$2:$LEAN_PATH"
  for m in Ordowski224PellCertificate Ordowski224Corner Ordowski224PrimePower Ordowski224EvenFirstVariation Ordowski224EvenWindow; do
    lean --root="$1" -DwarningAsError=true -o "$2/$m.olean" "$1/$m.lean"
  done' bash "$proofs" "$out"
```

Replayed on 2027-01-01 on the exact isolated five-file bundle, exit 0 for every module with warnings as errors. The final endpoint prints:

```text
'Ordowski224.EvenFirstVariation.five_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All printed axiom lists contain only those standard three axioms. No custom axioms, proof placeholders, external conjectures, or finite enumeration of the unbounded exponents are required.
