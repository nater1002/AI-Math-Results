# ALR-0012 | Ordowski 猜想的固定五素数无限族排除

[English](README.md) · [证明](PROOF.md) · [验证](VERIFICATION.md) · [来源](SOURCES.md)

**版本 1.0.0 · L3（Lean 内核验证）。**

设 $A(n)$ 为模 $n$ 的不同平方剩余个数，包含零。任取五个相互独立的正整数 $k_1,\ldots,k_5$，均满足 $k_i\equiv1\pmod{15}$，令

$$N=31^{2k_1}61^{2k_2}151^{2k_3}181^{2k_4}421^{2k_5}.$$

**定理：** $A(N)(A(N)-1)\nmid N^2-1$。

通过真实素数幂平方剩余计数与中国剩余定理，假设存在整数商 $K$，则必须同时满足 $1157\le K\le1160$ 以及 $K\equiv8\pmod{15}$，两项条件矛盾。五个半指数均可独立无限增长，不是对有限个指数的枚举。

[Lean 源码](proofs/Ordowski224EvenWindow.lean) 中定理 `Ordowski224.EvenFirstVariation.five_not_dvd` 直接采用原始自然数整除式。无未证外部猜想依赖。此结论只排除指定五素数支撑下的一个无限族，不代表一般五素因子情形或完整猜想已解决。

研究、形式化和验证均有 AI 协助，未获独立专家同行评审，不主张首发优先权。
