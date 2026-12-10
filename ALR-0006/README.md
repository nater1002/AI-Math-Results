# ALR-0006 | Exact Pell-orbit exclusions for four Ordowski quotients

Version 1.0.0 · **L3, complete Lean proof for the stated exclusion**. [简体中文](README.zh-CN.md)

Let $A(n)$ count square residues modulo $n$, including zero. If $n$ has exactly five distinct prime factors, its least prime is 3, and its second prime is at least $9{,}371$, then $A(n)(A(n)-1)$ does not divide $n^2-1$. All exponents may be arbitrary positive integers. This lowers the unconditional cutoff from $755{,}836$. [Previous cutoff](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0003-v1.0.0)

The proof excludes the equation $n^2-1=KA(A-1)$ for positive integers $n,A$ under these conditions.

| Quotient $K$ | Sufficient condition for exclusion |
| ---: | --- |
| 1543 | $11\mid A$ |
| 1750 | $31\mid A$ |
| 1786 | $9\mid n$ and $2\mid A$ |
| 1813 | $9\mid n$ |

The exact equations map to generalized Pell equations. Two algorithms agree on 26 orbit seeds. Lean checks seed completeness, all orbit indices, and the combination with the quotient bounds. This excludes quotient 1786 whenever the exponent of 3 is exactly five, and independently excludes 1750 whenever it is exactly four. Earlier local solubility for 1786 concerns congruence witnesses to the original equation. The full conjecture remains open. [Full proof](PROOF.md) · [Reproduction](VERIFICATION.md) · [Local solubility](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0004-v1.0.0) · [Original question](https://oeis.org/A000224)

The research, proof and replay were developed by AI in Codex. The repository maintainer organizes and publishes the results. Priority has not been established. This work has no independent human review or peer review. [Sources](SOURCES.md) · [MIT License](LICENSE)
