# Ordowski's congruence with the three largest primes repeated

Let $A(n)$ count the square residues including zero. We exclude $A(n)(A(n)-1)\mid n^2-1$ for $n=pq^e r^f s^g$, where $p<q<r<s$ are prime and $e,f,g\ge2$. [OEIS A000224](https://oeis.org/A000224) · [Related general four-prime bound](https://github.com/lefttosolve2/open-math-agents/pull/174977)

## Ordered windows and finite prime bounds

Even moduli are excluded by parity. For a hypothetical odd counterexample put $K=(n^2-1)/(A(n)(A(n)-1))$. Write $\rho(t)=t^j/(2A(t^j))$ at each of the repeated primes, with $j$ its exponent. The square-count formula gives $1<\rho(t)<1+1/t$. Define
$$
L=\frac{16p}{p+1},\quad T=L\rho(q),\quad S=T\rho(r),\qquad \frac{n}{A(n)}=S\rho(s).
$$
By the [higher-power window](ordowski224-largest-power.md) at $s$ and $K>(n/A(n))^2$,
$$
S^2<K<S^2(1+1/(s-2))^2.
$$
Since $s-2\ge r>q$, this implies the two earlier windows $T^2<K<T^2(1+1/r)^4$ and $L^2<K<L^2(1+1/q)^6$. In particular $K>144$, and $L(1+1/q)<16$ since $q>p$. Using $r\ge7$ and $s-2\ge9$ gives
$$K<256(8/7)^2(10/9)^2=1638400/3969<413.$$
If $p\ge2047$, the four-factor lower bound $256(p/(p+1))^8$ is above 255 and the upper bound $256(1+1/p)^4$ is below 257. This leaves only 256, which the [square-quotient obstruction](ordowski224.md) rules out. The same obstruction rules out all square quotients in the initial range. Thus $p<2047$ and $145\le K\le412$, nonsquare.

With $p,K$ fixed, invert the sextic comparison for $q$ by bisection. The expansion $(1+1/q)^6\le1+63/q$ for $q\ge1$ gives an exclusive upper ceiling for the inversion. Apply the local discriminant condition at $p$ with exponent one and at $q$ with exponent at least two. For each $p,q,K$ use the largest possible squared scale $T$ below $K$ in the window for $r$. In each parity the scale increases with $q^{e+1}$, so the upper scale is its limit if that is below $\sqrt K$, and otherwise its value at the last admissible power, when one exists. This gives 725 preliminary cells and 16,919 $(K,p,q)$ cells, over 102 quotients.

With $p,q,r$ fixed, put $F=(16p(q+1)(r+1))^2$, $H=K((p+1)qr)^2$. For $F<H$ use the limiting scale to bound $s-2$. For $F>H$ apply the [joint limit comparison](ordowski224-first-three-power.md) to $q^{e+1}$ and $r^{f+1}$. With $c_*=2q+1$, $d_*=2r+1$ and $C=c_*+d_*+1$, the cutoff is $z=\max(c_*d_*,\lceil4CF/(F-H)\rceil)$. If both powers are at least $z$, then $S^2>K$ and the branch is impossible. Fix one power below $z$ and use the same upper scale construction in the other exponent. If the resulting squared scale relative to $K$ is $u/v<1$, then the upper window gives $s\le2+\lfloor(u+\sqrt{uv})/(v-u)\rfloor$. The [generator](../experiments/ordowski224_largest_three_power_bounds.py) computes this either by integer square root or by checking both adjacent integer inequalities at a proposed endpoint. An inaccurate proposal falls back to exact bisection. All acceptance decisions are integer comparisons.

The two runs agree on 19,305,811 fourth-prime cells and give
$$
p\le977,\quad q\le66533,\quad r\le87810469,\quad
s\le321296401052168,\qquad N=16p(q+1)(r+1)(s+1)<2^{97}.
$$
The caps $p\le1013$, $q\le66541$ from the first 16,919 cells are also valid. [Bound receipt](../checkpoints/ordowski224-largest-three-power/base-bounds.tsv)

## Bound the three exponent parameters

Fix the four bases. Then $n/A(n)$ is a product of three factors $h/(h+c)$ times the limiting rational scale $N/D$, with $D=(p+1)qrs$ and $h=t^{j+1}$ at each repeated prime. Let $F=N^2$, $H=KD^2$. After fixing any subset of the powers, absorb their factors into the rational scale and use the same notation for its new squared coefficients. Nonsquareness gives an integral gap between $F$ and $H$ at every stage.

Every remaining correction is bounded by $C_0=2s+1$. If every unfixed power is at least $Z\ge C_0$, the [three-factor denominator bound](../proofs/Ordowski224FirstThreePower.lean) gives $n/A(n)\ge NZ/[D(Z+C)]$ with $C=7C_0<2^{53}$. If $F>H$, the [joint-tail scale](../proofs/Ordowski224FirstSecondPower.lean) contradicts $K>(n/A(n))^2$ whenever $4CF\le Z$. If $F<H$, then $A(n)\ge Z/[2(s+1)]$ and the [integer upper gap](../proofs/Ordowski224FirstLastPower.lean) excludes the branch whenever $A(n)-1>F$. Indeed $K<(n/A(n))^2(1+1/(A(n)-1))\le F(1+1/(A(n)-1))/D^2$. We have $2(s+1)<2^{50}$.

With a limiting numerator below $2^b$, choosing $Z=2^{2b+55}$ ensures both contradictions. Thus at least one remaining power is below $Z$. Successively fixing such a power gives the cutoffs $2^{249}$, $2^{747}$ and $2^{2241}$, using $b=97,346,1093$. Every possible order of fixing the powers is covered. Since the first power $p<2^{10}$, any counterexample has $n<2^{3247}$ and $2A(n)-1<2^{3248}$.

## Exact exclusion

The two Pell engines test every positive solution with $y<2^{3248}$ for all 102 admissible nonsquare quotients. For each point, the verifier recovers the first-power smallest divisor and the next repeated divisor within the admissible lists. In a true counterexample the least such divisors are exactly $p,q$. With $B=A(p)A(q^e)$, it tests $B\mid(y+1)/2$ and the strict quartic window in $r$ relaxed to $r\ge q+2$. No point passes these tests. A separate Python prefix run uses least prime divisors from the global bounds and the square-unit sum at $q$, without the finer $(K,p,q)$ filter, and also finds zero qualifying prefixes.

~~~bash
set -euo pipefail
python3 experiments/ordowski224_largest_three_power_bounds.py --fourth
python3 experiments/ordowski224_largest_three_power_bounds.py --fourth --checked-endpoints
run=$(mktemp -d)
python3 experiments/ordowski224_largest_three_power_bounds.py --prefix-table > "$run/prefix.tsv"
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_first_third_power.cpp \
  -lgmpxx -lgmp -o "$run/check"
"$run/check" 145 338 3248 2097152 bands largest-three "$run/prefix.tsv" > "$run/bands.tsv"
python3 experiments/ordowski224_first_third_power.py --first-k 145 --stop-k 338 \
  --orbit-seeds --quotient-table "$run/prefix.tsv" \
  | "$run/check" 145 338 3248 2097152 orbits largest-three "$run/prefix.tsv" > "$run/orbits.tsv"
cmp "$run/bands.tsv" "$run/orbits.tsv"
python3 experiments/ordowski224_largest_three_power_bounds.py --independent-prefix-replay
~~~

Each Pell engine checks 86,886 points. The counts and coordinate sums modulo $2^{64}$ agree for each quotient. The candidate and unresolved counts are zero. [Calculation receipt](../checkpoints/ordowski224-largest-three-power/full-range.tsv). Lean checks the inequalities cited in the power reduction. The full theorem uses the written bounds and integer enumeration outside Lean.
