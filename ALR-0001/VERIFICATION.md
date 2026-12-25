# Verification and reproduction — ALR-0001 v1.12.0

## Exact scope and actual result

The final theorem `Ordowski224.at_most_four_prime_factors_original` in [OrdowskiLowrankComplete.lean](proofs/OrdowskiLowrankComplete.lean) verifies the original finite-set square residue count definition, $n>1$, and $\omega(n)\le4$. It includes even inputs and all positive exponents. The unrestricted conjecture for $\omega(n)\ge5$ is not solved.

On 2026-12-25, all 94 necessary local Lean modules were strictly compiled in dependency order (independent certificate groups were checked in parallel). The final complete theorem passed actual kernel compilation; the [kernel receipt](KERNEL_RECEIPT.md) records the observed standard axioms, proof scope and all source groups. The full original input count and finite reduction are covered by checked Lean theorems. No `sorry`, `admit`, `native_decide`, custom axiom or external Python/C++ result serves as a proof dependency. This was actual per-module verification of the entire final import closure, not a fresh build of the unrelated complete research repository. The public package is configured for an independent Lake rebuild.

## Self-contained source replay

The following files are shipped together: [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), the exact 94 Lean files listed in [SOURCE_BLOBS.tsv](SOURCE_BLOBS.tsv), and [verify.py](verify.py). All source inputs are included and no private repository, cloud directory, external certificate generator, or paid service is required. Older releases' historical source files may coexist in the public repository, but none outside the explicit 94-module dependency closure is needed.

1. Use an ordinary Lean installation (elan) and Python ≥3.11. From the result folder, run:
   ```sh
   elan toolchain install leanprover/lean4:v4.36.0
   python3 verify.py --sources-only
   ```
2. For an optional faster build using Mathlib's official pinned cache:
   ```sh
   python3 verify.py --cache
   ```
   Or run `python3 verify.py` to build without requesting the optional cache. The script verifies the source roster and Git blob hashes, exact Lean version, pinned dependency revisions, and absence of proof-hole commands. It calls `lake build +OrdowskiLowrankComplete:olean` (all transitive local imports), checks all expected compiled modules and the unchanged lock file, then runs `#check` and `#print axioms` on the final statement. It exits unsuccessfully unless the checked result and axiom set match.
3. On systems with enough time and memory, `lake build` also builds the configured library target; it includes all 94 roots.
   ```sh
   lake env lean --stdin <<'LEAN'
   import OrdowskiLowrankComplete
   #check Ordowski224.at_most_four_prime_factors_original
   #print axioms Ordowski224.at_most_four_prime_factors_original
   LEAN
   ```
   Expected final foundations: `[propext, Classical.choice, Quot.sound]`. The full certificate rebuild is computed, not sampled, and can take substantial time. Existing successful artifacts may be reused by Lake's normal incremental build.

Version pins: Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, all transitive dependencies locked in the manifest.

## Why the finite checks cover the infinite scopes

Rank ≤2: Pattung's verified prime, nonprime prime-power and two-prime arguments and checked original square-count/CRT connections cover the inputs.

Rank 3: verified normalization and parity reduce to ordered distinct odd primes with positive exponents. The three cases squarefree, one repeated exponent, and multiple repeated exponents exhaust the possible exponents; each branch has its actual theorem. The one-repeat checker has 243 checked packets, and the multiple-repeat branch has a proved height bound and 16 checked quotient groups comprising 609 seeds and 10,253 orbit blocks of width 48. Certificate correctness is itself proved.

Rank 4: a true candidate has the actual CRT product of four local counts. All 16 choices of exponent-one versus exponent-at-least-two positions are allowed by the actual sorted factorization and scale analysis. The low range forces $K>16$. In the middle range $17\le K<256$, exact scale bounds and checked height coverage bound the search in the generalized Pell equation $X^2-KY^2=4-K$. Positive unit descent and determinant band completeness cover every relevant seed, and the block checker covers every orbit index through the proven height. All twenty quotient groups passed. For $K\ge256$, the verified high-quotient proof bounds $K<1024$, with exact small-count and height tables and all 48 interval statements checked; every case is excluded, so it proves $K<256$. The contradiction eliminates every odd rank-four candidate. The original definition and actual count screening are necessary throughout; arbitrary free Pell points are not treated as actual counterexamples. Parity excludes even inputs. The final total theorem uses all three completed rank components, not an assumed certificate-completeness proposition.

The numbers of blocks and states cited here describe visits by the checked certificate implementation, not necessarily distinct mathematical solutions. All third-party proofs and the project's changes are credited in [SOURCES.md](SOURCES.md).

## Review and limitations

AI carried out the proof adaptation and replay. Independent expert human review and professional peer review have not been obtained. Kernel verification applies to the formal statement exactly as written; the remaining unrestricted conjecture is not proved. No priority claim is made for the credited external proofs. Historical L2 research evidence remains accessible in the [v1.11.0 release](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0001-v1.11.0).
