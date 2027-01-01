# ALR-0013 | 三块母体与真实删块的共同整除界

[English](README.md) · [证明](PROOF.md) · [验证](VERIFICATION.md) · [来源](SOURCES.md)

**版本 1.0.0 · L3（Lean 内核验证）。**

设 $A(n)$ 为模 $n$ 的不同平方剩余个数（含零）。令 $N=MPQ$，其中 $M>1$，三个输入块为两两互素的正整数。假设原等式 $N^2-1=K A(N)(A(N)-1)$，且 $K$ 为整数。记 $C=A(M)$，
$$Z_P=\gcd((MP)^2-1,A(MP)(A(MP)-1)),\quad Z_Q=\gcd((MQ)^2-1,A(MQ)(A(MQ)-1)).$$
令 $R=M^2(C^2+K(1-C))-C^2$，则
$$\gcd(Z_P,Z_Q)\mid\operatorname{lcm}(|M^2-1|,|R|),\qquad R\ne0.$$
该结论包含素数2的完整赋值，不要求两个删块对象本身满足原整除式，也不要求子商为整数。它是原猜想候选的必要条件，不是一般合数排除。

[Lean 源码](proofs/ThreeBlockDaughterReceipt.lean) 的主要定理为 `Ordowski224.Daughters.actual_three_block_receipt`。不依赖未证外部猜想。研究、形式化和验证有 AI 协助，无独立专家同行评审，不主张首发优先权。
