# Reproduction and verification

Lean v4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

A standard CRT finite-product lemma is isolated locally, replacing the private dependency; no private class-group or other research module is imported. The three already-public prerequisite modules from ALR-0005 are included unchanged. The bundle is standalone relative to Mathlib.

From a checkout of the pinned Mathlib project:

```sh
lake exe cache get Mathlib.Tactic Mathlib.Data.ZMod.Basic Mathlib.Algebra.Field.ZMod Mathlib.Data.Finset.Prod Mathlib.RingTheory.ZMod.UnitsCyclic Mathlib.Data.Nat.Sqrt Mathlib.Data.Nat.GCD.BigOperators Mathlib.RingTheory.Polynomial.Resultant.Basic Mathlib.Topology.Algebra.Polynomial Mathlib.Topology.Order.IntermediateValue
proofs=/absolute/path/to/ALR-0015/proofs
out=$(mktemp -d)
lake env bash -c 'set -e
  export LEAN_PATH="$2:$LEAN_PATH"
  for m in Ordowski224PellCertificate Ordowski224Corner Ordowski224PrimePower Ordowski224TranslatedResultants Ordowski224TranslatedSeparation Ordowski224TranslatedNonzero; do
    lean --root="$1" -DwarningAsError=true -o "$2/$m.olean" "$1/$m.lean"
  done' bash "$proofs" "$out"
```

Actual replay on 2027-01-02 Beijing time: the exact published target modules compiled successfully, with warnings as errors. The shared identical prerequisite modules were compiled once for all three packages. The primary theorem reports:

```text
'Ordowski224.Translated.actual_translate_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All checked axiom reports contain only these standard axioms. No new axioms, placeholders, external conjectures or numerical approximation as proof of an exact claim are required.
