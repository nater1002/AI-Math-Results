# ALR-0012 | A fixed five-prime infinite family in Ordowski's conjecture

[简体中文](README.zh-CN.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md)

**Version 1.0.0 · L3 (Lean kernel verified).**

Let $A(n)$ count distinct squares modulo $n$, including zero. For all independently chosen positive integers $k_1,\ldots,k_5$ with $k_i\equiv1\pmod{15}$, set

$$N=31^{2k_1}61^{2k_2}151^{2k_3}181^{2k_4}421^{2k_5}.$$

**Theorem:** $A(N)(A(N)-1)\nmid N^2-1$.

The proof uses the genuine prime-power square counts and the CRT product. An integer quotient $K$ would have to satisfy both $1157\le K\le1160$ and $K\equiv8\pmod{15}$, which is impossible. All five half-exponents are independently unbounded; no finite enumeration of them is required.

Lean verifies the original natural-number divisibility statement `Ordowski224.EvenFirstVariation.five_not_dvd` in [the endpoint module](proofs/Ordowski224EvenWindow.lean). The proof needs no unproved external conjecture. This is one fixed-support family, not a proof for all five-prime inputs or the full conjecture.

AI assisted the research, formalization and verification; no claim of originality or independent expert peer review.
