# ALR-0011 | 完整输出素数幂切分与输入行匹配界

[English](README.md) · [证明](PROOF.md) · [验证](VERIFICATION.md) · [来源](SOURCES.md)

**版本 1.0.0 · L3（Lean 内核验证）。**

对任意有限非空整数族 xᵢ≥2，令 A=∏xᵢ。输出切分 U 从 A 的完整素数幂中选取一部分；输入行选择 S 得到 Qₛ=∏_{i∈S}xᵢ。令 g=gcd(Qₛ,U)，定义匹配代价 d(S,U)=log(Qₛ/g)+log(U/g)。

- J=Σᵢ(log xᵢ−max_{q|xᵢ} v_q(xᵢ) log q)，即每行除去最大素数幂对数质量后的余量总和。
- D=max_U min_S d(S,U)，即所有输出切分中最坏的最优整行匹配代价。

**定理：J/4 ≤ D ≤ J。**

[Lean 源码](proofs/OutputCutMinimax.lean) 的完整自然数定理 `OutputCutMinimax.Natural.actualOutputCutMinimax` 验证了约分后的分子分母对数、整素数幂切分以及两个极值。对行数、素数赋值和各行素因子的重合没有限制。

在 Ordowski 猜想中可以取真实局部平方计数 xᵢ=A(pᵢ^eᵢ)。它刻画了通过整行重建输出切分的定量障碍。不过，下界见证只是某个切分，不保证恰好对应 n−1 或 n+1 的实际因子分配。不是一般合数排除，不包含另行研究的依赖 abc 或 Vojta 的渐近推论。

研究及形式化有 AI 协助，无独立人类专家同行评审，不主张首发优先权。
