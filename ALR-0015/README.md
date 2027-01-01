# ALR-0015 | Nonzero two-sided resultants for fixed translated prime rows

[简体中文](README.zh-CN.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md)

**Version 1.0.0 · L3 (Lean kernel verified).**

Fix a positive core $M$, a nonempty finite set of distinct integer offsets $c_i$, and an integer $t$ such that $p_i=2(t+c_i)-1$ are distinct odd primes coprime to $M$. Put $N=M\prod p_i$ and $C=A(M)$, with the zero-inclusive square count. For an integer shift $h$, define
$$F(X)=C\prod_i(X+c_i)-h,\quad G_s(X)=M\prod_i(2(X+c_i)-1)-s,$$
and $R_s=|\operatorname{Res}(F,G_s)|$. The general finite gcd statement gives $\gcd(A(N)-h,N-s)\mid R_s$. If $|h|\le1$, and either the number of rows is at least six or $C\ge8, M\ge5$, then $R_1,R_{-1}$ are nonzero. If $m=|A(N)-h|>0$ divides $N^2-1$, then
$$m\mid R_1R_{-1},\qquad m\le R_1R_{-1}.$$
This applies to both actual counts ($h=0,1$), including shared valuations at 2, with fixed offsets and core. It does not cover arbitrary repeated-prime exponents or prove the full conjecture.

The [Lean endpoint](proofs/Ordowski224TranslatedNonzero.lean) is `Ordowski224.Translated.actual_translate_ceiling`. No unproved external conjecture is used. AI-assisted research and formalization; no independent expert review or priority claim.
