# ALR-0015 | 固定平移素数行的双侧结果式非零界

[English](README.md) · [证明](PROOF.md) · [验证](VERIFICATION.md) · [来源](SOURCES.md)

**版本 1.0.0 · L3（Lean 内核验证）。**

固定正整数核心 $M$、非空有限组互异整数偏移 $c_i$，以及整数 $t$，使 $p_i=2(t+c_i)-1$ 为互异奇素数且均与 $M$ 互素。令 $N=M\prod p_i$，$C=A(M)$（平方剩余计数含零）。对整数平移量 $h$，定义
$$F(X)=C\prod_i(X+c_i)-h,\quad G_s(X)=M\prod_i(2(X+c_i)-1)-s,$$
以及 $R_s=|\operatorname{Res}(F,G_s)|$。有限公因子判据给出 $\gcd(A(N)-h,N-s)\mid R_s$。若 $|h|\le1$，并且行数至少六，或者 $C\ge8,M\ge5$，则 $R_1,R_{-1}$ 非零。若 $m=|A(N)-h|>0$ 且 $m\mid N^2-1$，则
$$m\mid R_1R_{-1},\qquad m\le R_1R_{-1}.$$
该定理包括 $h=0,1$ 的真实两种计数及素数2的重叠赋值；适用于固定核心和偏移，不扩展到任意重复指数，也不是完整猜想的证明。

[Lean 源码](proofs/Ordowski224TranslatedNonzero.lean) 的主要定理为 `Ordowski224.Translated.actual_translate_ceiling`。不依赖未证外部猜想。研究、形式化和验证有 AI 协助，无独立专家同行评审，不主张首发优先权。
