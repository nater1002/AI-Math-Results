# ALR-0010 | Ordowski 同余的双侧整二次证书

[English](README.md) · [证明](PROOF.md) · [验证](VERIFICATION.md) · [来源](SOURCES.md)

**版本 1.0.0 · L3（Lean 内核验证，限本文证书）。**

设 A(n) 是模 n 不同平方剩余的个数（含零）。如果 n>1 且 A(n)(A(n)−1) 整除 n²−1，记 A=A(n)、n²−1=KA(A−1)。则存在整数因子分配

**ab=A，cd=A−1，uac=n−1，vbd=n+1，uv=K。**

设 h=ua²−vd²，j=vb²−uc²，U=ju。在满足 α²=(K−2)α−1 的整二次代数中，记 ξ=A(1+α)−1、λ=b(1+α)+uc，可严格推出：

**hj=K−4，Ua²=KA−2+2n，aλ=ξ+n，λ²=Uξ，Nm(ξ)=n²，Nm(λ)=nU。**

Lean 还验证了迹、λ 的整性，以及 K>2 时在任一实根处的正性（K>4 时为两个不同的实根）。

[完整 Lean 定理](proofs/Ordowski224OrientedSignedCertificate.lean) 为 `Ordowski224.OrientedSigned.actualCountCertificate`。分配从原始整除关系直接构造，不预设 n−1 与 n+1 互素，因此涵盖 2 的共享因子。对素因子数量和指数没有限制。

**适用范围：** 这是必要代数证书，不是新的合数排除或完整猜想证明。后续窄理想类结论尚未形式化。本结果不依赖 abc、Vojta、GRH 等未证猜想。研究及形式化有 AI 协助，暂无独立人类专家同行评审，不主张首发优先权。
