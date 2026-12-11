# ALR-0006 | Exact quotient exclusions and last-prime bounds in Ordowski's conjecture

Version 1.5.0 · **L2 at 4,638 and L3 at 9,371**. [简体中文](README.zh-CN.md)

Let $A(n)$ count square residues modulo $n$, including zero. If $n$ has exactly five distinct prime factors, its least prime is 3, and its second prime is at least $4{,}638$, then $A(n)(A(n)-1)$ does not divide $n^2-1$. All exponents may be arbitrary positive integers. The prime sieve and the complete second-prime-4657 search cover the addition $[4638,4673)$. Two enumeration routes agree on all 1,107,127 retained cells, which are excluded by unrounded rational verification. [Proof](PROOF-INVERSE.md) · [Receipts](4657.tsv) · [Previous release](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0006-v1.4.0)

Lean proves that a counterexample in this five-prime family with second prime at least 4,076 must have quotient 1822 and exponent at least eight at 3. It also checks the last-prime inequalities and a joint bound on the smaller of the two final primes. The finite check for the 4,638 cutoff runs outside Lean. The cutoff at 9,371 retains a complete kernel proof. [Lean quotient reduction](proofs/Ordowski224AnchorQuotients.lean) · [Reproduction](VERIFICATION.md)

Two new L3 exclusions apply for any number of prime factors. If the exact exponent at 3 is 13 modulo 42 or 14 modulo 46, then the quotient cannot be 1822. The corresponding count divisors are 43 and 47, which are each incompatible with $3\mid n$ on every positive Pell orbit. [Lean proof](proofs/Ordowski224Quotient1822Guard.lean)

For arbitrary positive $n,A$, Lean excludes quotient 1822 if $3^7\mid n$ and any of $4409,4421,4523,4561,4591,4649,4691$ divides $n$. The divisibility conditions require incompatible index residues on each Pell orbit. The finite search uses the exclusion of 4691. [Prime-factor proof](proofs/Ordowski224Quotient1822Guard.lean)

An additional L3 theorem excludes quotient 1822 whenever $27\mid n$ and $23\mid A(n)$. In particular it excludes quotient 1822 for every modulus whose exponent at 3 is congruent to 5 or 8 modulo 22, regardless of the other prime factors. [Count-divisor proof](proofs/Ordowski224Quotient1822Guard.lean)

The same independent count-divisor condition works with 4561 in place of 23. It applies whenever $27\mid n$ and 4657 has exact exponent two in $n$. [Count-divisor proof](proofs/Ordowski224Quotient1822Guard.lean)

The Lean proof excludes the equation $n^2-1=KA(A-1)$ for positive integers $n,A$ under these conditions.

| Quotient $K$ | Sufficient condition for exclusion |
| ---: | --- |
| 1543 | $11\mid A$ |
| 1750 | $31\mid A$ |
| 1786 | $9\mid n$ and $2\mid A$ |
| 1813 | $9\mid n$ |
| 1822 | $27\mid n$ and at least one of $23,4561$ divides $A$ |
| 1822 | $3\mid n$ and at least one of $43,47$ divides $A$ |

The exact equations map to generalized Pell equations. Two algorithms agree on 26 orbit seeds for the earlier four exclusions and six seeds at quotient 1822. Lean checks seed completeness, all orbit indices, and the combination with the quotient bounds. This excludes quotient 1786 whenever the exponent of 3 is exactly five, and independently excludes 1750 whenever it is exactly four. Earlier local solubility for 1786 concerns congruence witnesses to the original equation. The full conjecture remains open. [Full proof](PROOF.md) · [Reproduction](VERIFICATION.md) · [Local solubility](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0004-v1.0.0) · [Original question](https://oeis.org/A000224)

The research, proof and replay were developed by AI in Codex. The repository maintainer organizes and publishes the results. Priority has not been established. This work has no independent human review or peer review. [Sources](SOURCES.md) · [MIT License](LICENSE)
