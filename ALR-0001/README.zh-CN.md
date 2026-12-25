# ALR-0001 | 至多四个不同素因子的 Ordowski 同余

[English](README.md) · 版本 1.12.0 · **L3（Lean 内核验证）**

设 $A(n)$ 为模 $n$ 的不同平方剩余个数（包含零），$\omega(n)$ 为不同素因子的个数。

**定理：** 对任意 $n>1$，只要 $\omega(n)\le4$，则

$$A(n)(A(n)-1)\mid n^2-1\quad\Longleftrightarrow\quad n\text{ 是奇素数}.$$

素因子的大小及每个素因子的正整数指数均不受限制。特别地，恰含三个或四个不同素因子的所有整数都不满足该整除关系。没有素因子数量上界的完整 [Ordowski 猜想（OEIS A000224）](https://oeis.org/A000224) 仍然开放。

## 实际内核验收的原始命题

[OrdowskiLowrankComplete.lean](proofs/OrdowskiLowrankComplete.lean)：

```lean
theorem Ordowski224.at_most_four_prime_factors_original
    (n : ℕ) (hn : 1 < n) (hc : n.primeFactors.card ≤ 4) :
    (n.Prime ∧ n ≠ 2) ↔
      residueCount n * (residueCount n - 1) ∣ n^2 - 1
```

`residueCount` 是项目中原有的有限集平方剩余计数定义（含零），见 [Ordowski224Corner.lean](proofs/Ordowski224Corner.lean)。最终定理没有预先给定素数范围、指数形态、商、外部计算的高度表或任何额外数学假设。

## 证明结构与本次版本的增量

- 至多两个素因子：将 Markus Pattung 的完整形式化证明与本项目原始计数、已验证的素数幂公式和中国剩余定理接通。
- 三个素因子：覆盖平方自由、恰有一个重复指数、至少两个重复指数三类，并通过已署名的 Left to Solve 证明验证全部有限归约与证书。
- 四个素因子：对假设的奇数反例定义整数商 $K=(n^2-1)/(A(n)(A(n)-1))$。低商证明推出 $K>16$；中间商 $17\le K<256$ 通过经验证的尺度界、广义 Pell 解种子与完整轨道覆盖、真实计数筛排除；高商证明又从实际计数推出 $K<256$，所需有限范围和算术表均在 Lean 内验证。因此不存在这种奇数反例；偶数由原始计数的奇偶性排除。

1.11.0 版已经以本项目独立的区间归约和 Pell 计算给出三、四素因子完整分类的 **L2** 计算机辅助证明，并对商 337 的特定情形完成 L3 核验，见不可变的 [1.11.0 版 Release](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0001-v1.11.0)。1.12.0 版的主要增量是对已有外部形式化数学成果的署名移植、原始定义对接、逐模块独立内核复验与统一命题集成，将整个至多四素因子的分类提升至 L3；不将外部作者的原证明或思想声称为 AI-Math-Lab 新发现。

本次实际在锁定的 Lean 4.36.0/Mathlib 环境编译全部 94 个必要本地模块，最终定理的实际公理依赖为 `[propext, Classical.choice, Quot.sound]`。没有证明空洞、自定义公理，也没有把外部数值计算当作可信证明。公开包包含全部源码、锁定版本和复现脚本。

[验证与复现](VERIFICATION.md) · [来源署名及许可证](SOURCES.md) · [实际内核核验收据](KERNEL_RECEIPT.md)。

本工作使用 AI 辅助数学研究、外部证明移植、Lean 代码与验证；项目所有者负责项目层面的研究指导与审阅。目前尚未经过独立人类数学专家审核或专业同行评审。形式验证所覆盖的是上述精确的有界素因子数量定理，并非完整猜想。
