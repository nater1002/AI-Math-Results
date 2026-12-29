# Kernel verification and reproduction

The original two new source files were strictly checked on 25 December 2026 in Lean 4.36.0 (official release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Both actual compilations exited 0 with `-DwarningAsError=true` and produced .olean files (596336 and 240048 bytes). All four theorem declarations' `#print axioms` results contained only subsets of the standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, or custom axiom. In the same original verification environment the necessary earlier local source dependencies were recompiled and their axiom reports checked.

On 29 December 2026, the two new files were fetched from their checked source commits and compared by Git blob ID with the exported copies. The six other local dependency blobs match previously published copies. No new Lean build was executed for this publication; the evidence is the actual earlier recorded kernel check.

Exact file identities: [SOURCE_BLOBS.tsv](SOURCE_BLOBS.tsv). The complete theorem is `Ordowski224.Audit.genuine_all_row_floor_ledger`. Its scope is precisely the assumptions in the report, including odd (n), at least two actual distinct prime factors, and the full quotient equality.

## Independent reproduction

From this result directory with Lean installed via elan:

```bash
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
git -C .lake/packages/mathlib rev-parse HEAD # expected fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lake build +Ordowski224AuditTrueRows:olean
lake env lean --stdin <<'LEAN'
import Ordowski224AuditTrueRows
#check Ordowski224.Audit.genuine_all_row_floor_ledger
#print axioms Ordowski224.Audit.genuine_all_row_floor_ledger
LEAN
```

The locked `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` and all eight local source modules are provided. Lake builds the import closure, not any private work. Inspect the exit status and axiom report. No external numerical computation or conjectural analytical input is used.
