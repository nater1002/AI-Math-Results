# Ordowski's congruence with the first and third primes repeated

Let $n=p^e q r^f s$ for ordered primes $p<q<r<s$ and $e,f\ge2$. This note gives a finite reduction and reproducible enumeration. [OEIS A000224](https://oeis.org/A000224) · [Related four-prime height bound and reduction](https://github.com/lefttosolve2/open-math-agents/pull/174977)

## Quotient and base bounds

Exclude even moduli by parity, and for a hypothetical odd counterexample write $K=(n^2-1)/(A(n)(A(n)-1))$. Pairing the first-power $q$ with the larger repeated $r$ makes the product of their modulus-to-count ratios strictly less than four. The first-power window at $s$ therefore gives $K<(8p^e/A(p^e))^2\le4096/9$. The four-factor lower bound gives $K>256(p/(p+1))^8>4$. A square quotient forces $4n<K-4$, impossible here. The same argument as for the [repeated smallest prime](ordowski224-smallest-power.md) gives $p<2047$.

Write $h=p^{e+1}$ and $c=p+2$ or $2p+1$ according to parity. Put $V=8p^e/A(p^e)=16(p+1)h/[p(h+c)]$. Each of the remaining three modulus-to-count ratios is at least $2q/(q+1)$, including the repeated $r$. Thus
$$V^2(q/(q+1))^6<K<V^2.$$
These are the exact inequalities used for the second-prime bound in the [smallest-position search](ordowski224-smallest-power.md). For each $p,K$ the minimum admissible power in each parity yields $q+1\le1{,}604{,}277$ and in particular $q<2^{21}$.

With $p,e,q$ fixed, set $T=4p^e q/[A(p^e)A(q)]$. The reversed mixed window at the repeated $r$ and first-power $s$ gives $T^2<K$. The first-power upper window at $s$ gives $K<T^2(1+1/r)^2$. Write $T=N_1h/[D_1(h+c)]$ with $N_1=8(p+1)q<2^{35}$ and $D_1=pA(q)<2^{31}$. Put $F_1=N_1^2$ and $H_1=KD_1^2<2^{71}$. When $F_1<H_1$, the limiting scale gives
$$r<\frac{F_1+\sqrt{F_1H_1}}{H_1-F_1}<2^{72}.$$
When $F_1>H_1$, $T<\sqrt K$ instead forces $h<c(H_1+\sqrt{F_1H_1})/(F_1-H_1)<2^{84}$. The exact numerator and denominator of $T$ are then below $2^{119}$ and $2^{116}$, respectively. Inverting the same upper window with those exact integers gives $r<2^{242}$. The equality of $F_1,H_1$ is impossible because $K$ is nonsquare.

## Bound both powers and the last prime

Fix the three bases and let $j=r^{f+1}$. Write $d$ for the parity correction at $r$. The first-power window at $s$ uses the scale
$$W_{e,f}=\frac{2p^e q r^f}{A(p^e q r^f)}=\frac ND\frac{h}{h+c}\frac{j}{j+d},
\qquad N=8q(p+1)(r+1)<2^{277},\quad D=p r A(q)<2^{273}.$$
If $N^2\le KD^2$, its upper window excludes the branch. Otherwise, as in the [adjacent-endpoint bound](ordowski224-third-power.md), the irrational center $\sqrt K/(N/D-\sqrt K)$ has floor $t<2N^2$ and both endpoint margins are positive integers.

For $h,j\ge Z=2^{1912}$, use $c_*=2p+1$, $d_*=2r+1$, and $C=c_*+d_*+1<2^{244}$. Since $Z\ge c_*d_*$, the product $(1+c/h)(1+d/j)$ is at most $1+C/Z$, by the [Lean inequality](../proofs/Ordowski224FirstThirdPower.lean). Also $1/A(p^e q r^f)\le 2(r+1)/Z$. Thus the two endpoint tests apply with virtual power $Z$, correction $C$, and reciprocal-count numerator $v=2(r+1)$. Their sufficient thresholds $27N^6C$ and $5N^4v$ are both below $2^{1912}$. Consequently one of $h,j$ is below $Z$.

Fix that small power in the rational limit for the other. The new numerator satisfies $N'<2^{2189}$, and the remaining correction and reciprocal-count numerator are each at most $2^{243}$. The same single-power endpoint thresholds are below $2^{13384}$. Hence the other power is below $2^{13384}$ and the core $M=p^e q r^f$ is below $2^{15317}$. The [first-power last-prime divisor lemma](../proofs/Ordowski224Corner.lean) gives $s<2M^2$, so $y=2A(n)-1<4M^3<2^{45953}$.

## Refined uniform height

The larger analytic bound above is useful as a separate finite reduction. For an efficient replay, compute the exact maximum of the necessary third-prime bound over the first two primes, quotient and parity. The [generator](../experiments/ordowski224_first_third_power.py) does this as follows.

1. For each odd prime $p<2047$ and eligible nonsquare $K$, require the discriminant condition at $p^2$. For each parity take its first eligible $h$ in the inequality $K<V^2$. Write $U$ and $G$ for the squared numerator of $V$ and $K$ times its squared denominator at that first power. Monotonicity within the parity and Bernoulli give $q+1<6U/(U-G)$.
2. For each prime $q$ in this interval require the discriminant condition at $q$ and $p\nmid(q+1)/2$. The latter is necessary because $A(q)\mid A(n)\mid n^2-1$. The discriminant tests are the [prime-power local square condition](ordowski224.md).
3. With $p,q,K$ and parity fixed, maximize the allowed $T$ as a function of $h$. If $F_1<H_1$, use the limit. If $F_1>H_1$, use the last power in the parity satisfying $T^2<K$, starting at the first eligible $h$ from step 1 and multiplying by $p^2$. If the first power already fails this upper window there is no candidate in the parity. Invert the strict squared bound for $r$ at that scale. The radical calculation takes the exact floor with integer square root. The independent bisection applies directly to $H r^2<F(r+1)^2$ for the resulting integer coefficients $F<H$. It uses $r+1<2H/(H-F)$ as an exclusive ceiling. A [Lean lemma](../proofs/Ordowski224FirstThirdPower.lean) verifies the ordered monotonicity underlying the cutoff.

The two endpoint calculations agreed on 34,639 surviving $(p,K,\text{parity},q)$ cells. Across those cells, $p\le503$, $q\le167423$, $r\le6234652178$, and the limiting numerator $N$ above is at most $317322548216473968<2^{59}$. In particular $q<2^{18}$, $r<2^{33}$, $C<2^{35}$, and $v\le2^{34}$.

Apply the same endpoint argument with $Z=2^{394}$. This exceeds both sufficient thresholds $27N^6 C$ and $5N^4v$, and $c_*d_*$. Thus at least one of $h,j$ is below $2^{394}$. Fixing that power gives the other limit a numerator less than $2^{453}$. Its correction and reciprocal-count numerator are at most $2^{34}$. Both sufficient thresholds are less than $2^{2758}$. Therefore $M<2^{394+2758+18}=2^{3170}$ and $0<y<4M^3<2^{9512}$. The resulting exhaustive domain covers all positive integral solutions to $x^2-Ky^2=4-K$ at the 432 nonsquare quotients in $[5,456)$ within this height.

## Exact verifiers

The [GMP replay](../experiments/ordowski224_first_third_power.cpp) independently obtains norm points by the denominator-band method and by generalized Pell orbits. The band method updates the norm coefficients by an [identity checked in Lean](../proofs/Ordowski224FirstThirdPower.lean). Its square-root proposal on bounded machine integers is corrected by exact integer comparisons before testing equality. The orbit method accepts only a positive norm-one unit and distinct positive seeds whose inverse unit step has nonpositive first coordinate. The Python seed generator uses SymPy's generalized Pell solver. Both routes use the same prime and final-factor checks, and compare the count and modular coordinate sums per quotient. At 1024 bits both agree with the earlier Python verification count of 125,711 points.

At the full refined height, both methods agree over all 432 quotients and 1,166,702 positive Pell points. Three entries reach the third-prime check, none survives, and no trial interval is unresolved. The [seven-shard receipt](../checkpoints/ordowski224-first-third-power/full-range.tsv) covers the entire quotient range. The theorem is computer-assisted. Its full execution and the finite global bound calculation are outside Lean.

A separate Python replay of quotients 295 and 318 uses the square-unit sum for the first repeated-prime count, direct prime division, and radical-free third-prime cutoffs. It gives the following terminal certificates. None of the odd primes in the last column divides the relevant remainder $n/(p^e q)$.

| $K$ | $p$ | $e$ | $q$ | Bit length of $y$ | Inclusive upper bound on $r$ | Primes in $(q,r_{\rm max}]$ |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 295 | 11 | 2 | 23 | 2831 | 27 | empty |
| 295 | 11 | 2 | 29 | 4411 | 35 | 31 |
| 318 | 7 | 3 | 11 | 2129 | 14 | 13 |

For any retained odd $n=x/2$, recover the smallest prime $p$ within its proved bounds and remove its full $e$th power, requiring $e\ge2$. The count at that power must divide $A(n)=(y+1)/2$. The least remaining prime $q$ must occur exactly once and its count multiplied by $A(p^e)$ must divide $A(n)$. Use the exact scale $T$ to bound $r$. If a required trial interval extends above the trial cap, the verifier records an unresolved case. Once $r$ is found, remove its full power and check the remaining integer $s$ for order, parity, and its required count as a first-power prime. Any integer passing all conditions is reported even when composite.

~~~bash
source scripts/activate.sh
python3 experiments/ordowski224_first_third_power.py --check-bounds
python3 experiments/ordowski224_first_third_power.py --check-bounds --radical-free
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_first_third_power.cpp \
  -lgmpxx -lgmp -o check-first-third
./check-first-third 5 456 9512 > band.tsv
python3 experiments/ordowski224_first_third_power.py --orbit-seeds \
  | ./check-first-third 5 456 9512 2097152 orbits > orbit.tsv
cmp band.tsv orbit.tsv
~~~
