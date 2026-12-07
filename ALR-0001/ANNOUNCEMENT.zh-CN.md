ALR-0001 v1.6.0 排除了形如 $n=p^e q^f r s$ 的 Ordowski 反例，其中素因子递增，且两个指数 $e,f$ 均至少为二。

利用商与素因子顺序得到的精确界为 $2A(n)-1<2^{10853}$。两种 Pell 枚举器各在 628 个非平方商值下检查了 1,787,147 个正整数点。没有候选通过前缀检查。

**L2 计算机辅助证明。** Lean 验证辅助不等式和恒等式，有限枚举在 Lean 外执行。完整猜想仍开放。原创优先权、独立人工审查和同行评审尚未确认。

[中文报告]({{RESULT}}/README.zh-CN.md) · [证明与复现]({{RESULT}}/notes/ordowski224-first-second-power.md) · [版本 Release]({{RELEASE}})
