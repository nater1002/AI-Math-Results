# AI-Math 成果

[English](README.md) · [简体中文](README.zh-CN.md) · [全部 Release](https://github.com/nater1002/AI-Math-Results/releases)

## 研究目标与当前状态

[Ordowski 猜想（OEIS A000224）](https://oeis.org/A000224)：设 A(n) 为模 n 的不同平方剩余数（含零），对于 n>1，A(n)(A(n)−1) 整除 n²−1 当且仅当 n 为奇素数。

已完整排除至多四个不同素因子的合数；五个及以上不同素因子的任意情形仍开放。以下各项严格按其假设和验证范围理解。L3 表示所列范围通过 Lean 内核；L2 是有明确计算辅助证明但并非完整内核核验；L1 为可复现有限证据。数学重要性与形式化等级不同。

## 一、完整分类结果

- [ALR-0001 | Ordowski 同余：至多四个不同素因子的完整 Lean 验证](ALR-0001/README.zh-CN.md) · L3 · [v1.12.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0001-v1.12.0) <!-- ALR-0001 -->

## 二、特殊无限族、计数类型与商的排除

- [ALR-0002 | Ordowski 同余中的素数幂配对](ALR-0002/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0002-v1.0.0) <!-- ALR-0002 -->

- [ALR-0003 | Ordowski 同余的五素因子第二素因子界](ALR-0003/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0003-v1.0.0) <!-- ALR-0003 -->

- [ALR-0005 | Ordowski 猜想中的素数幂计数分支](ALR-0005/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0005-v1.0.0) <!-- ALR-0005 -->

- [ALR-0006 | Ordowski 猜想的精确商排除与末素因子界](ALR-0006/README.zh-CN.md) · L2 / 部分 L3 · [v1.5.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0006-v1.5.0) <!-- ALR-0006 -->

- [ALR-0012 | Ordowski 猜想的固定五素数无限族排除](ALR-0012/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0012-v1.0.0) <!-- ALR-0012 -->

## 三、必要条件、结构与有限算术辅助定理

- [ALR-0007 | Ordowski 同余的双尺度高度上界](ALR-0007/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0007-v1.0.0) <!-- ALR-0007 -->

- [ALR-0008 | Ordowski 同余的两项有限算术界（Lean 验证）](ALR-0008/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0008-v1.0.0) <!-- ALR-0008 -->

- [ALR-0009 | Ordowski 同余的全行取整余差（Lean 验证）](ALR-0009/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0009-v1.0.0) <!-- ALR-0009 -->

- [ALR-0010 | Ordowski 同余的双侧整二次证书](ALR-0010/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0010-v1.0.0) <!-- ALR-0010 -->

- [ALR-0011 | 完整输出素数幂切分与输入行匹配界](ALR-0011/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0011-v1.0.0) <!-- ALR-0011 -->

- [ALR-0013 | 三块母体与真实删块的共同整除界](ALR-0013/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0013-v1.0.0) <!-- ALR-0013 -->

- [ALR-0014 | 真实平方计数商的素数指数严格重排](ALR-0014/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0014-v1.0.0) <!-- ALR-0014 -->

- [ALR-0015 | 固定平移素数行的双侧结果式非零界](ALR-0015/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0015-v1.0.0) <!-- ALR-0015 -->

## 四、局部可解性与方法限制（不是反例）

- [ALR-0004 | Ordowski 同余中商为 1786 的局部可解性](ALR-0004/README.zh-CN.md) · L3 · [v1.0.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0004-v1.0.0) <!-- ALR-0004 -->

## 五、负面结果与反控（非定理发布）

- [ANR-0001 | Ordowski 猜想的负面结果与精确反控](ANR-0001/README.zh-CN.md) · L1 <!-- ANR-0001 -->
