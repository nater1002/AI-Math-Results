# ALR-0013 | Three-block common divisor bound for true deleted inputs

[简体中文](README.zh-CN.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md)

**Version 1.0.0 · L3 (Lean kernel verified).**

Let $A(n)$ count distinct squares modulo $n$, including zero. Let $N=MPQ$, with $M>1$ and positive pairwise coprime integers $M,P,Q$. Assume the original equality $N^2-1=K A(N)(A(N)-1)$ for an integer $K$. Write $C=A(M)$ and
$$Z_P=\gcd((MP)^2-1,A(MP)(A(MP)-1)),\quad Z_Q=\gcd((MQ)^2-1,A(MQ)(A(MQ)-1)).$$
Put $R=M^2(C^2+K(1-C))-C^2$. Then
$$\gcd(Z_P,Z_Q)\mid\operatorname{lcm}(|M^2-1|,|R|),\qquad R\ne0.$$
The theorem keeps every prime-power layer, including 2. Neither deleted input is assumed to satisfy the original divisibility, nor is its quotient assumed integral. This is a necessary condition, not a general composite exclusion.

The [Lean endpoint](proofs/ThreeBlockDaughterReceipt.lean) is `Ordowski224.Daughters.actual_three_block_receipt`. No unproved external conjecture is used. AI-assisted research and formalization; no independent expert review or priority claim.
