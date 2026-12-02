# ALR-0001 | Ordowski 平方剩余猜想的两个情形

[English](README.md) · 版本 1.1.0 · **L2 计算机辅助证明**

设 $A(n)=|\{x^2\bmod n:0\le x<n\}|$，计数包含零。Ordowski 猜想问，对 $n>1$，$A(n)(A(n)-1)\mid n^2-1$ 是否恰在 $n$ 为奇素数时成立。我们证明，以下两类 $n$ 均不满足整除关系。

1. $n$ 恰有三个不同的素因子，各指数为任意正整数。
2. $n=pqrs^e$，其中 $p<q<r<s$ 均为素数，$e\ge1$ 为任意整数。1.1.0 版将此前的平方自由情形扩展至最大素因子的任意正指数。

完整猜想仍然开放。结果由 AI-Math-Lab 独立获得，原创优先权尚未确认。Formal Conjectures 的相关 PR 覆盖至多两个不同素因子，其 Issue 记录了有界搜索和更早的特殊情形。[OEIS A000224](https://oeis.org/A000224) · [PR #8773](https://github.com/google-deepmind/formal-conjectures/pull/8773) · [Issue #8766](https://github.com/google-deepmind/formal-conjectures/issues/8766)

## 证明与验证

证明使用平方剩余计数、商的严格界和必要的模条件。对新增的 $e\ge2$ 情形，两种生成器得到相同的 18,374 个枚举单元。按单元分别计数，主程序检查了 516,959,921 个第三素因子条目。模筛留下 812 个最大素因子与指数奇偶性组合，全部被素数幂整除条件排除。复核程序逐一精确计算候选区间的中心，并用关于 $s^e$ 的二次方程排除了全部 812 个组合。

- [三素因子证明](notes/ordowski224.md)、[四素因子平方自由证明](notes/ordowski224-squarefree4.md)及[最大素因子重复的四素因子证明](notes/ordowski224-largest-power.md)
- [复现命令、精确结果和覆盖审查](VERIFICATION.md)
- [此前的 Lean 引理](proofs/Ordowski224.lean)、[新增 Lean 引理](proofs/Ordowski224LargestPower.lean)及[参考文献](references/ordowski224.md)

辅助引理已通过 Lean 内核检查，仅使用标准公理。完整定理依赖书面的有限归约和精确枚举，仍待进行端到端 Lean 形式化。后续方向包括形式化枚举覆盖，并处理前三个素因子之一重复的情形。

## 工作分工与审查

研究、程序和报告主要由 Codex 中的 AI 自主完成，AI-Math-Lab 维护者负责组织和发布。所报告的验证包括计算交叉检验与 AI 证明审查。成果目前尚未经过独立人工审查或同行评审。

## 许可证

在著作权适用的范围内，本成果包中的原创代码和随附文档采用 MIT 许可证。引用的第三方材料适用其各自的条款。[许可证全文](README.md#license)
