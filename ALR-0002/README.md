# ALR-0002 | Paired prime powers in Ordowski's congruence

[简体中文](README.zh-CN.md) · Version 1.0.0 · **L3 under the stated error bound**

Ordowski's conjecture asks whether $A(n)(A(n)-1)\mid n^2-1$ characterizes the odd primes among integers $n>1$, where $A(n)$ counts distinct square residues modulo $n$, including zero. [OEIS A000224](https://oeis.org/A000224)

**Theorem.** Let $n$ have $r\ge2$ distinct prime factors, all at least 5. Partition their powers into singletons and disjoint pairs $u,v^e$ where $u$ is at exponent 1 and $e\ge2$. Assign $1/p$ to singleton $p^e$, and $|u-v|/[v(u+1)]+2/v^2$ to a pair. If their sum $E$ satisfies $(4^r+1)(2E+1/A(n))\le1$, the divisibility fails. Lean checks this entire statement against the original finite-set square count. [Proof and explicit cutoffs](PROOF.md) · [Verification](VERIFICATION.md)

The ratio from a first power falls below its limit while the ratio from a higher power exceeds it. Pairing close primes cancels the first-order changes. For five prime factors with two such pairs, each gap at most 20, the sufficient least-prime cutoff is 2,096. For six prime factors with three such pairs and the same gap bound, it is 747. These are written corollaries with exact integer checks for the example values. They impose no upper bound on a prime or exponent. Part of the five-or-more-prime range and the unrestricted conjecture remain open.

The work was carried out by AI in Codex. There has been no independent human review or peer review. The related public results include a general fixed-count height bound and the unconditional large-smallest-prime obstruction. Priority for the paired bound is unconfirmed. [Sources](SOURCES.md) · [MIT License](LICENSE)
