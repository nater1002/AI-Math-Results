# Kernel verification and reproduction

The source was checked on 25 December 2026 using Lean 4.36.0 (official release commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The build produced .olean files and exited 0 for each of the three modules, with warnings promoted to errors. The verification record reported:

```text
Ordowski224.Audit.mixed_phi_intersection_bound: [propext, Classical.choice, Quot.sound]
Ordowski224AuditPhi: exit 0
Ordowski224.Audit.floor_sandwich: [propext, Classical.choice, Quot.sound]
Ordowski224.Audit.corner_unpaid_bound: [propext, Classical.choice, Quot.sound]
Ordowski224.Audit.genuine_two_block_floor_remainders: [propext, Classical.choice, Quot.sound]
Ordowski224AuditFloor: exit 0
```

The original-count dependency (Corner) was compiled unchanged; all six axiom reports therein listed only the same standard three. No sorry, admit, or custom axioms occur in the published theorem sources.

## Exact export

The following Git blob IDs identify the three unchanged successfully checked sources:

- `proofs/Ordowski224Corner.lean`: `582682f90cee77d965ad1126b20f525dadebb1cd`
- `proofs/Ordowski224AuditPhi.lean`: `9285407c2cdd44ac61389923bb86a5494ffd5d4b`
- `proofs/Ordowski224AuditFloor.lean`: `eba02f46bab0c26927c38801899765271603e527`

The source for Corner is also identical to the already-public ALR-0007 copy. The two new files were compared with the original checked source revisions before export. A new build was not executed for this release; the evidence is the recorded actual earlier kernel check.

## Reproduce independently

Install Lean using the supplied lean-toolchain and a Lake environment using the locked lakefile.toml and lake-manifest.json. From this result's directory:

```bash
lake exe cache get Mathlib.Data.Nat.Factorization.Basic Mathlib.Data.Nat.Totient \
  Mathlib.Data.ZMod.Basic Mathlib.Algebra.Field.ZMod Mathlib.Data.Finset.Prod \
  Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity
git -C .lake/packages/mathlib rev-parse HEAD # expected fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lake build
```

The included project configuration is a reproduction convenience; the original successful invocation checked the three files directly in dependency order with `lean -DwarningAsError=true` in the locked Mathlib Lake environment. Confirm the Mathlib revision remains pinned and inspect all printed axiom lists. Neither external analytical hypotheses nor a computer search is imported. **The L3 designation covers only the two finite original-count implications and their proved helpers, not the complete conjecture.**
