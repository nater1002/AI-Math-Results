# ALR-0014 | 真实平方计数商的素数指数严格重排

[English](README.md) · [证明](PROOF.md) · [验证](VERIFICATION.md) · [来源](SOURCES.md)

**版本 1.0.0 · L3（Lean 内核验证）。**

设 $A(n)$ 为含零的不同平方剩余数，定义实数商 $Q(n)=(n^2-1)/(A(n)(A(n)-1))$。任取不同奇素数 $p<q$，与二者互素的正整数 $M$，以及 $1\le a<b$，则
$$Q(Mp^a q^b)<Q(Mp^b q^a).$$
较大指数放在较小素数上，会严格增大含完整 $A(n)-1$ 因子的商，无需假设商是整数。固定递增素数支撑与正指数多重集时，指数递增排列达到最小值，递减排列达到最大值。若仅有两个指数档位，$r$ 个素数中恰有 $k$ 个处于高档且 $0<k<r$，任一指定实商对应的排列数至多为 $\left\lfloor\binom{r}{k}/(\max(k,r-k)+1)\right\rfloor$。
该定理不是对整数商不存在性的证明。

[Lean 源码](proofs/ExponentSwap.lean) 的主要定理为 `Ordowski.Rearrange.true_swap`。不依赖未证外部猜想。研究、形式化和验证有 AI 协助，无独立专家同行评审，不主张首发优先权。
