# Reproduction and verification

Lean **v4.36.0**, Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The standalone source imports Mathlib.Algebra.QuadraticAlgebra.Integral, Mathlib.Basic.Real.Basic, and Mathlib.Tactic; no private project dependency.

Install the pinned Lean toolchain, clone the pinned Mathlib tree and fetch its required cache modules, then from that Mathlib Lake project run:

```sh
lake exe cache get Mathlib.Algebra.QuadraticAlgebra.Integral Mathlib.Basic.Real.Basic Mathlib.Tactic
lake env lean -DwarningAsError=true /absolute/path/to/proofs/Ordowski224OrientedSignedCertificate.lean
```

Observed on 2027-01-01: exit code 0. The top-level `#print axioms` output:

```text
'Ordowski224.OrientedSigned.actualCountCertificate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The source has no `sorry`, custom axiom or trusted external numeric assertion. This receipt verifies the complete stated certificate, not the full Ordowski conjecture.
