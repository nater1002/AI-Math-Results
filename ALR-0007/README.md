# ALR-0007 | A two-scale height bound for Ordowski's congruence

[简体中文](README.zh-CN.md) · [Proof](PROOF.md) · [Lean replay](VERIFICATION.md) · [Prior work](SOURCES.md)

**v1.0.0 · L3 for the explicit height bound below.** The result limits the size of a hypothetical counterexample once the number of prime factors is fixed. It does not settle the conjecture.

## Statement

For an odd integer $n>1$, let $A(n)$ count the distinct squares modulo $n$, **including zero**. Write $r=\omega(n)$ for the number of distinct prime factors and $t$ for the sum of their multiplicities capped at two. A prime to the first power contributes one; a prime to any higher power contributes two. If $r\ge5$, then

$$
A(n)(A(n)-1)\mid n^2-1
\quad\Longrightarrow\quad
n\le \big(600\cdot1728^r\big)^{2\cdot7^{\lceil t/2\rceil}}.
$$

There is no upper restriction on the number or size of the prime factors, their exponents, their spacing, or the quotient. The bound still grows with $r$. No exhaustive search of the bounded domains is asserted.

## Why use pairs of scales?

Each ordered local update changes an integer pair representing a partial count ratio. Testing the nonzero integer discrepancy at every step separately gives a cubic growth estimate. Comparing discrepancies across an update yields an additional exact divisibility relation. Unless its residual vanishes, two consecutive updates cost an exponent of at most seven rather than nine. Parity prevents consecutive vanishing residuals; a three-step estimate handles the remaining placement issue.

For general exponents, the earlier [effective height reduction](SOURCES.md) has a factor $3^t$ in its upper estimate for $\log n$. The displayed expression here has a factor $(\sqrt7)^t$ instead. This is an asymptotic comparison of formulas, not a pointwise improvement at every small rank or a separate Lean certification of the prior work. Fixed-rank finiteness itself predates this result.

## Proof status

[The final theorem](proofs/Ordowski224ScaleHeight.lean) starts from the [finite image of squaring](proofs/Ordowski224Corner.lean). Its complete local import closure is included. It uses no numerical search or external certificates. The axiom report contains only `propext`, `Classical.choice`, `Quot.sound`.

AI assisted with the derivation, formalization and review. The build and axiom audit were repeated separately on the same source code; this is not a second independent mathematical proof or human peer review. No priority claim is made. [License](LICENSE).
