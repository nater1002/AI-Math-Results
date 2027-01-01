# Proof outline / 证明概要

Let $p$ be an odd prime and $h\ge1$. The exact even-exponent count is

$$x=A(p^{2h})=\frac{p^{2h+1}+p+2}{2(p+1)}.$$

Set $m_p=(p^2-p+2)/2$, $l_p=p^2/m_p$, $u_p=2(p+1)/p$. Then $x\ge m_p>1$ and $l_p\le p^{2h}/x<u_p$. These are proved for the original square-residue count in `even_ratio_bounds`.

For the fixed prime set $P=\{31,61,151,181,421\}$, write $M=\prod m_p$, $L=\prod l_p$, $U=\prod u_p$. CRT gives $A=A(N)\ge M$ and $L\le N/A\le U$. Exact rational arithmetic yields $1156<L^2$ and $U^2 M<1161(M-1)$. If $N^2-1=K A(A-1)$, these bounds give $1156<K<1161$, so $1157\le K\le1160$. See `five_window`.

Write the five primes as $p_i=1+15c_i$ with $c_i=2,4,10,12,28$. For $k_i\equiv1\pmod{15}$, the true count expansion modulo $15^2$ gives $2(A-1)\equiv15S\pmod{15^2}$ and $N^2\equiv1+60S\pmod{15^2}$, where $S=\sum_i k_i c_i\equiv56\pmod{15}$. Also $15\mid(A-1)$. Put $b=(A-1)/15$. Reducing the *same* candidate equation gives

$$2b\equiv56\pmod{15},\qquad Kb\equiv4\cdot56\pmod{15}.$$

Thus $b\equiv13$ and $K\equiv8\pmod{15}$. This contradicts the integer window. See `actual_first_variation`, `five_phase`, `no_five_completion` and `five_not_dvd`. The kernel proof uses full integer arithmetic rather than floating-point approximations or exponent enumeration.

中文：先用真实偶指数素数幂计数的有理上下界压缩整数商，再利用同一候选的模 $225$ 一阶展开，将商锁定在模 $15$ 的余数类。四个可能整数都不在该余数类，因而矛盾。所有指数均可独立增长。
