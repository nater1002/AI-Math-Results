# Reproduction and verification

Lean v4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This is a standalone Mathlib module.

Reproduce from the pinned Mathlib Lake project:

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Data.Nat.Factorization.Basic Mathlib.Algebra.Order.BigOperators.Expect Mathlib.Data.Finset.Max Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Fintype.Pi Mathlib.Basic.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake env lean -DwarningAsError=true /absolute/path/to/proofs/OutputCutMinimax.lean
```

Observed on 2027-01-01: exit 0; all six `#print axioms` commands return exactly `[propext, Classical.choice, Quot.sound]`. In particular:

```text
'OutputCutMinimax.Natural.actualOutputCutMinimax' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The source contains no proof placeholder, custom axiom, native decision oracle, or external arithmetic conjecture. The finite integer matching theorem and its supporting weighted inequality are verified. No asymptotic corollary is included.
