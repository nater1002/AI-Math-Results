# Actual kernel verification receipt

Date: 2026-12-25. This is a record of an actual successful per-module build of the complete local proof dependency closure, not a predicted future result.

### Environment and source transfer

- Lean 4.36.0, release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; Lake dependencies pinned.
- Full local import closure: **94 compiled modules**, comprised of six original/compatibility modules, 38 rank-three modules, 24 lower/middle rank-four modules, and 26 upper-quotient/rank-at-most-two/assembly modules. All necessary local .olean artifacts actually existed after successful compilation.
- The recorded source provenance is captured by 94 Git blob identifiers in [SOURCE_BLOBS.tsv](SOURCE_BLOBS.tsv). On transfer, 55 saved source files were byte-identical to the compiler inputs, and the other 39 matched exactly after terminal-line-feed normalization; no other source discrepancy was present.
- The actual Lean commands used the pinned Mathlib environment and `-DwarningAsError=true`. Source-level cosmetic lint options and the middle certificate group's unreachable-tactic warning (an empty Fin 0 case) were disabled as needed; no kernel check was disabled. Proof sources were mechanically adapted for deprecated names and compatible syntax. All actual proof dependencies use only standard Lean foundations.

### Actual successful checks

| Stage | Observed successful result |
| --- | --- |
| Original count and arithmetic compatibility | Exact finite-set definition, odd prime and prime-power formula, CRT, quotient equivalence and related foundational proof modules compiled. |
| Rank ≤2 | Complete Pattung-based original-count proof, strict exit 0. |
| Rank 3 | All 38 modules; 243 one-repeat certificate packets; 16 multiple-repeat quotient groups, 609 seeds, 10,253 blocks of width 48 (492,144 screen positions); final original-count theorem strict exit 0 at 09:09:18 UTC. |
| Rank 4 low and middle $K<256$ | Strict exit 0 for lower quotient theorem, coverage core, 20 interval modules (K=17..255), 769 seeds and 10,260 blocks of width 48 (492,480 screen positions), aggregate, and original-count wrapper (08:56:11 UTC). |
| Rank 4 high $K\ge256$ | Verified height table (3,840 cases), small-count table (196,608 cases), orbit core, 48 quotient intervals (K=256..1023), 200 active quotients, 882 seeds, 26,543 blocks of width 48 (1,274,064 state visits). All 12 independently compiled certificate modules strict exit 0 by 09:09:34 UTC. |
| Rank 4 complete and final rank ≤4 | Both complete original-count statements actually compiled at approximately 09:10 UTC. All explicit theorem dependencies were consumed from the verified module outputs. |

Observed final axiom logs:
```text
'Ordowski224.three_prime_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ordowski224.rank_four_exact_no_k_below_256' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrdowskiExternalHigh.high_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ordowski224.rank_four_exact_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ordowski224.four_prime_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ordowski224.rank_three_exact_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ordowski224.at_most_four_prime_factors_original' depends on axioms: [propext, Classical.choice, Quot.sound]
OrdowskiLowrankComplete: exit 0
```

Every middle and high interval axiom report contained only those standard axioms (some high intervals used a subset). No unsafe external checker is relied upon. See [verification instructions](VERIFICATION.md) for independent replay and [source credits](SOURCES.md) for the credited prior proofs. The theorem is not an unrestricted proof of the Ordowski conjecture.
