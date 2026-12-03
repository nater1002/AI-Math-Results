# Ordowski's congruence with both largest primes repeated

This note gives a finite reduction and exact search for $n=pqr^e s^f$ with primes $p<q<r<s$ and exponents $e,f\ge2$. The search excludes $A(n)(A(n)-1)\mid n^2-1$ throughout this factorization family. The public four-prime reduction proves a general bound and leaves its exclusion hypothesis open. The targeted source search for this two-repeat placement found the general reduction and no matching exact exclusion. [OEIS A000224](https://oeis.org/A000224) · [Four-prime Pell reduction](https://github.com/lefttosolve2/open-math-agents/pull/121117) · [Four-prime bound](https://github.com/lefttosolve2/open-math-agents/pull/174977)

## Quotient and first three primes

As in the existing proofs, assume $n$ is odd and let $K=(n^2-1)/(A(n)(A(n)-1))$. Write $B=A(p)A(q)$, $L=4pq/B$, $a=A(p)$, and let $S_e=2pqr^e/A(pqr^e)$. Apply the [higher-power window](ordowski224.md) at $s$. The core count is at least two, so $s^2\le2(A(n)-1)$ by $A(s^2)=(s^2-s+2)/2$. The [neighboring-prime ratio bound](ordowski224-largest-power.md) gives $S_e<8p/a$. Since $s-2>p$,
$$K<[S_e(1+1/(s-2))]^2<[(8p/a)(1+1/p)]^2=256.$$
On the other side, each repeated prime contributes a ratio strictly greater than two, since its positive square-count correction is less than the prime power. Thus $K>(n/A(n))^2>L^2>4$. Square quotients fail as before. The bound $L^2\ge256(1-4/(p+1))$ gives $p<1023$.

For $F=(8p)^2$ and $H=Ka^2$, if $H<F$, the inequality $K>L^2$ yields $q<(H+\sqrt{FH})/(F-H)$. If $H>F$, the upper window and $s-2>q$ yield $K<[(8p/a)(1+1/q)]^2$, or $q<(F+\sqrt{FH})/(H-F)$. The [same finite prefix calculation](ordowski224-pell.md) gives $q<2^{19}$. With $F=(4pq)^2$ and $H=KB^2$, we have $F<H<2^{62}$. Because $S_e<L(1+1/r)$ and $s-2\ge r$, the upper window gives $F>H(r/(r+1))^4$. Hence Bernoulli's inequality gives $r+1<4H/(H-F)$ and in particular $r<2^{65}$.

## Last prime and both exponents

Write $h=r^{e+1}$, $j=s^{f+1}$, and let $c,d$ be the two corrections in the odd prime-power count formula. Put $N_1=4pq(r+1)$, $D_1=Br$, so $S_e=N_1h/(D_1(h+c))$. The window gives $S_e<\sqrt K$ and
$$s-2<\frac{S_e}{\sqrt K-S_e}.$$
Set $F_1=N_1^2<2^{192}$, $H_1=KD_1^2<2^{194}$. Equality is impossible as $K$ is nonsquare. If $F_1<H_1$, the ratio in the bound on $s-2$ is at most $(F_1+\sqrt{F_1 H_1})/(H_1-F_1)<2^{195}$. If $F_1>H_1$, the necessary $S_e<\sqrt K$ bounds
$$h<\frac{c(H_1+\sqrt{F_1 H_1})}{F_1-H_1}<2^{261},$$
using $c<2^{66}$. In that case use the exact $S_e=N_1h/[D_1(h+c)]$. The squared numerator is less than $2^{714}$ and $K$ times the squared denominator is less than $2^{718}$. The same rationalized bound gives $s-2<2^{719}$. Both branches have $s<2^{720}$.

Now let $N=4pq(r+1)(s+1)<2^{816}$, $D=Brs<2^{812}$, $F=N^2$, and $H=KD^2$. The modulus-to-count ratio is
$$\frac n{A(n)}=\frac ND\frac h{h+c}\frac j{j+d}.$$
Thus $F,H<2^{1632}$ and $c,d<2^{722}$. Lean verifies the [lower approximation to the paired correction](../proofs/Ordowski224TwoLargest.lean). The general quotient inequality is
$$(n/A(n))^2<K<(n/A(n))^2\left(1+\frac1{A(n)-1}\right).$$
If both $h,j\ge Z=2^{2360}$ and $F>H$, then the lower bound for $(n/A(n))^2$ is $(F/D^2)(1-2(c+d)/Z)$. This uses $1/(1+t)\ge1-t$ for $t\ge0$ and multiplication of nonnegative lower bounds. Since $2F(c+d)/Z<1$, it exceeds $K$ by the integral margin $F-H\ge1$. If $F<H$, use $A(n)\ge j/[2(s+1)]$ to get $A(n)-1>F$. The upper bound is then below $(F+1)/D^2\le K$. Consequently at least one power is smaller than $Z$.

Fix that power and absorb its factor into the numerator and denominator. The new $F',H'$ are below $2^{6354}$, since the fixed power is below $2^{2360}$ and its sum with the correction is below $2^{2361}$. For the other power $z\ge2^{7080}$ the remaining correction $c'$ satisfies $2F'c'/z<1$ and the count satisfies $A(n)-1>F'$. Use the same two arguments with the single remaining factor according to the sign of $F'-H'$. Thus the other power is below $2^{7080}$. In particular $n<2^{10+19+2360+7080}=2^{9469}$ and $y=2A(n)-1<2^{9470}$.

## Checkpoint

The [verifier](../experiments/ordowski224_two_largest.py) enumerates positive Pell points with $5\le K\le255$ and $y<2^{9470}$. It requires that $p,q$ are first powers, their square counts divide $A(n)$, and the bound on $r$ permits a next prime. It then finds the least remaining prime $r$ up to $\lfloor(4H-1)/(H-F)\rfloor-1$, requires $r^2\mid n/(pq)$, and removes the full $r$ power. The trial cap is 4096. If any prefix needs further trial division, the program explicitly counts it as unresolved.

For a remaining quotient $Q=n/(pqr^e)$ and residual count $C=A(n)/(B\,A(r^e))$, require integral $C\ge2$ and $Q>r$. The equations for even and odd $f$ respectively give $s(Q+1-2C)=2C-2$ and $s(Q+2-2C)=2C-1$. The verifier checks both exact divisions and tests the recovered integer base for order, oddness, and the required power and parity. The alternate test finds a maximal power representation and sums the square-unit counts. If $Q=s^f$ for prime $s$, this representation uses exactly that base and exponent. Both terminal checks were replayed on positive controls. [Lean affine identity](../proofs/Ordowski224TwoLargest.lean)

The relaxed method generates primes separately, uses the radical-free $q$ inequalities, and enumerates all ordered divisor pairs for $p,q$, including nonminimal ones. It considers every bounded $r$ for which $r^2$ divides the cofactor. For a possible third prime the count is computed from square units, and any residual candidate is counted as unresolved. This route shares the underlying height argument.

The full denominator-band and orbit runs each found 714,453 points in 238 quotient cases. Each retained 587 prefixes. Among them the largest third-prime bound was 1,149, and none had a square cofactor. All prefixes were excluded before the affine last-base step, with zero unresolved prime searches. The relaxed run independently obtained the same point count and retained 625 prefixes. One admitted a potentially repeated third base, and its square-unit count failed the required residual conditions. The relaxed run had zero unresolved entries.

~~~bash
python3 experiments/ordowski224_two_largest.py --self-check
python3 experiments/ordowski224_two_largest.py --bits 9470
python3 experiments/ordowski224_two_largest.py --bits 9470 --orbits
python3 experiments/ordowski224_two_largest.py --bits 9470 --relaxed-prefixes
~~~

Use the half-open quotient interval options `--first-k` and `--stop-k` to replay a shard.
