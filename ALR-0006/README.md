# ALR-0006 | Exact quotient exclusions and last-prime bounds in Ordowski's conjecture

Version 1.2.0 · **L2 at 5,150 and L3 at 9,371**. [简体中文](README.zh-CN.md)

Let $A(n)$ count square residues modulo $n$, including zero. If $n$ has exactly five distinct prime factors, its least prime is 3, and its second prime is at least $5{,}150$, then $A(n)(A(n)-1)$ does not divide $n^2-1$. All exponents may be arbitrary positive integers. The earlier cutoff was $9{,}200$. Two exact searches with an unrounded rational verifier cover the new range. The last-prime windows cover both exponent types and permit arbitrarily large primes at the start of the reduction. [New proof](PROOF-INVERSE.md) · [Ordered windows](PROOF-WINDOWS.md) · [Previous release](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0006-v1.1.0)

Lean proves that a counterexample in this five-prime family with second prime at least 4,687 must have quotient 1822 and exponent at least eight at 3. It also checks the monotonicity of the prime-power ratios and the last-prime inequalities. The finite check for the stronger cutoff runs outside Lean. The cutoff at 9,371 retains a complete kernel proof. [Lean proof](proofs/Ordowski224AnchorQuotients.lean) · [Reproduction](VERIFICATION.md)

The Lean proof excludes the equation $n^2-1=KA(A-1)$ for positive integers $n,A$ under these conditions.

| Quotient $K$ | Sufficient condition for exclusion |
| ---: | --- |
| 1543 | $11\mid A$ |
| 1750 | $31\mid A$ |
| 1786 | $9\mid n$ and $2\mid A$ |
| 1813 | $9\mid n$ |

The exact equations map to generalized Pell equations. Two algorithms agree on 26 orbit seeds. Lean checks seed completeness, all orbit indices, and the combination with the quotient bounds. This excludes quotient 1786 whenever the exponent of 3 is exactly five, and independently excludes 1750 whenever it is exactly four. Earlier local solubility for 1786 concerns congruence witnesses to the original equation. The full conjecture remains open. [Full proof](PROOF.md) · [Reproduction](VERIFICATION.md) · [Local solubility](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0004-v1.0.0) · [Original question](https://oeis.org/A000224)

The research, proof and replay were developed by AI in Codex. The repository maintainer organizes and publishes the results. Priority has not been established. This work has no independent human review or peer review. [Sources](SOURCES.md) · [MIT License](LICENSE)
