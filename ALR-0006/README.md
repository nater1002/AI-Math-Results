# ALR-0006 | Exact Pell-orbit exclusions for four Ordowski quotients

Version 1.1.0 · **L2 at 9,200 and L3 at 9,371**. [简体中文](README.zh-CN.md)

Let $A(n)$ count square residues modulo $n$, including zero. If $n$ has exactly five distinct prime factors, its least prime is 3, and its second prime is at least $9{,}200$, then $A(n)(A(n)-1)$ does not divide $n^2-1$. All exponents may be arbitrary positive integers. Lean checks the cutoff at $9{,}371$. The extension across $9200\le p<9371$ uses two exact implementations to exclude 6,113 prime tuples and all exponent families after reducing to quotient 1822. Its finite search is outside Lean. [L2 extension](PROOF-9200.md) · [Previous release](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0006-v1.0.0)

The Lean proof excludes the equation $n^2-1=KA(A-1)$ for positive integers $n,A$ under these conditions.

| Quotient $K$ | Sufficient condition for exclusion |
| ---: | --- |
| 1543 | $11\mid A$ |
| 1750 | $31\mid A$ |
| 1786 | $9\mid n$ and $2\mid A$ |
| 1813 | $9\mid n$ |

The exact equations map to generalized Pell equations. Two algorithms agree on 26 orbit seeds. Lean checks seed completeness, all orbit indices, and the combination with the quotient bounds. This excludes quotient 1786 whenever the exponent of 3 is exactly five, and independently excludes 1750 whenever it is exactly four. Earlier local solubility for 1786 concerns congruence witnesses to the original equation. The full conjecture remains open. [Full proof](PROOF.md) · [Reproduction](VERIFICATION.md) · [Local solubility](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0004-v1.0.0) · [Original question](https://oeis.org/A000224)

The research, proof and replay were developed by AI in Codex. The repository maintainer organizes and publishes the results. Priority has not been established. This work has no independent human review or peer review. [Sources](SOURCES.md) · [MIT License](LICENSE)
