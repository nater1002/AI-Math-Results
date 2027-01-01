# ALR-0014 | Strict rearrangement of the actual quotient by prime exponents

[简体中文](README.zh-CN.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md)

**Version 1.0.0 · L3 (Lean kernel verified).**

Let $A(n)$ count distinct squares modulo $n$, including zero, and $Q(n)=(n^2-1)/(A(n)(A(n)-1))$ as a real number. Let $p<q$ be distinct odd primes, $M>0$ coprime to both, and $1\le a<b$. Then
$$Q(Mp^a q^b)<Q(Mp^b q^a).$$
The larger exponent on the smaller prime increases the **complete quotient**, not merely the density ratio. No integrality of the quotient is assumed. On a fixed strictly increasing prime support, permutations of a fixed positive exponent multiset attain the minimum when exponents are increasing and the maximum when they are decreasing. For two depths, if exactly $k$ of $r$ primes have the higher depth with $0<k<r$, the number of assignments with any one prescribed real quotient is at most $\left\lfloor\binom{r}{k}/(\max(k,r-k)+1)\right\rfloor$.
This supporting theorem does not assert there is no integer quotient.

The [Lean endpoint](proofs/ExponentSwap.lean) is `Ordowski.Rearrange.true_swap`. No unproved external conjecture is used. AI-assisted research and formalization; no independent expert review or priority claim.
