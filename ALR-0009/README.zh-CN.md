# ALR-0009 | Ordowski 同余的全行取整余差

[English](README.md) · [数学证明](PROOF.md) · [验证与复现](VERIFICATION.md) · [参考来源](SOURCES.md)

**v1.0.0 · L3（一个有限算术辅助定理，Lean 内核已验证）。** 设 $A(n)$ 为模 $n$ 的不同平方剩余数，包含零。假设 $n>1$ 为奇数，至少含两个不同素因子，并且有自然数 $K$ 满足 $n^2-1=K A(n)(A(n)-1)$。

对 $n$ 的每一个实际素因子 $p$，令 $d_p=p^{v_p(n)}$，$x_p=A(d_p)$，$\rho_p=d_p^2\bmod x_p$。记

$$
 A=A(n),\quad B=A-1,\quad T=\prod_{p\mid n}\left\lfloor d_p^2/x_p\right\rfloor,\quad Y=KB-T,
$$

$$
 \Phi=\prod_{p\parallel n}(p-1),\qquad G=\gcd(A,\Phi).
$$

完整形式化定理 `Ordowski224.Audit.genuine_all_row_floor_ledger` 证明：

$$
 Y>0,\qquad AY=n^2-1-\prod_{p\mid n}(d_p^2-\rho_p),
$$

$$
 \forall p\mid n:\ (n/d_p)^2-1\le AY,\qquad
 \Phi\mid T,\quad G\mid Y+K,\quad \gcd(Y,G)=\gcd(K,G),\quad \gcd(B,T)\mid Y.
$$

该结果允许任意素因子指数和任意满足假设的有限秩。它说明候选解的逐行取整必然产生严格正余差，并给出余差的精确乘积恒等式与整除约束；它不构成新的合数排除结论，也没有解决完整猜想。[Lean 源码](proofs/Ordowski224AuditTrueRows.lean) 中不依赖解析数论猜想。

源码于 2026 年 12 月 25 日通过 Lean 内核检查。本次发布复用原始验证记录并导出完全相同的源码和依赖，没有重新运行大规模构建。推导、形式化和检查使用了 AI 辅助，尚无独立专家人工同行审查，不主张首创权。[MIT 许可](LICENSE)。
