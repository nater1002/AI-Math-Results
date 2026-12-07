# Ordowski's congruence with the two smallest primes repeated

Let $A(n)$ count square residues including zero. Consider $n=p^e q^f r s$ with primes $p<q<r<s$ and $e,f\ge2$. This note bounds the quotient, all prime bases and both exponents, then reduces the entire placement to an exact Pell check. The [general four-prime bound](https://github.com/lefttosolve2/open-math-agents/pull/174977) gives a broader finite reduction and leaves its finite exclusion separate. Related context and definitions are in [OEIS A000224](https://oeis.org/A000224) and the [three-prime proof](ordowski224.md).

## The quotient and second prime

Parity excludes even moduli. Assume an odd counterexample and put $K=(n^2-1)/(A(n)(A(n)-1))$. Both prime-power ratios are less than their limiting values $2(1+1/p)$ and $2(1+1/q)$. Applying the first-power window at $s$ and using $r/A(r)<2$ gives
$$K<256(1+1/p)^2(1+1/q)^2\le 655.36.$$
The general four-factor lower bound gives $K>256[p/(p+1)]^8>4$. A square quotient would force $4n<K-4$, impossible for this placement. When $K\le255$, Bernoulli's inequality gives $p<2047$ from the displayed lower bound. When $K\ge257$, the upper bound is strictly below $256(1+1/p)^4$, which at $p=2047$ is already less than 257. Thus $p<2047$ in either case.

Use $h=p^{e+1}$, $c=p+2$ for even $e$ and $c=2p+1$ for odd $e$, and $U=8p^e/A(p^e)=16(p+1)h/[p(h+c)]$. Since the $q$-power ratio is greater than two, both remaining bases exceed $q$, and the first-power upper window at $s$ holds,
$$U^2\left(\frac q{q+1}\right)^4<K<U^2(1+1/q)^2.$$
For fixed $p,K$, put $F=(16(p+1))^2$ and $H=Kp^2$. The squared scale is strictly increasing in $h$ in either parity and tends to $F/p^2$. If $F<H$, use that limit for the right-hand inequality. Otherwise use the largest permitted power below $K$ for the right-hand inequality, when that branch exists. For the branch above $K$, use the first eligible power in each parity for the left-hand inequality. Equalities with $K$ are impossible by nonsquareness. For scaled squared numerator and comparison coefficients $u,g$, the right-hand inversion is $q<(u+\sqrt{ug})/(g-u)$ when $u<g$. The left-hand inequality gives $q+1<4u/(u-g)$ when $u>g$. The floor in the strict rational bound is implemented by subtracting one from the integer numerator before division. The radical floor is exact because the radical is irrational.

Apply the necessary [prime-power discriminant condition](ordowski224.md) at $p$ with minimal exponent two. The [bound generator](../experiments/ordowski224_first_second_power_bounds.py) finds 781 possible $(p,K)$ cells, with the largest preliminary $q$ cap 600,218. The second calculation removes the radical from the inversion by bisecting the equivalent squared comparison. Apply the same discriminant condition at $q$ with minimal exponent two.

## The third prime

For fixed $p,q,K$, let $j=q^{f+1}$ with parity correction $d$, and put
$$V=\frac{4p^e q^f}{A(p^e)A(q^f)}
  =\frac{16(p+1)(q+1)}{p q}\frac h{h+c}\frac j{j+d}.$$
The first-power window gives $V^2(r/(r+1))^4<K<V^2$, since $s>r$. Consequently every known lower scale for $V$ whose square exceeds $K$ gives $r+1<4u/(u-g)$ for its corresponding coefficients $u>g$.

Now put $F=(16(p+1)(q+1))^2$, $H=K(p q)^2$, $c_*=2p+1$, $d_*=2q+1$, and $C=c_*+d_*+1$. If $F\le H$, the upper window already excludes the branch. Otherwise set
$$z=\max\{c_*d_*,\ \lceil 4 C F/(F-H)\rceil\}.$$
For $h,j\ge z$, the [compound denominator bound](../proofs/Ordowski224FirstThirdPower.lean) bounds $(1+c/h)(1+d/j)$ by $1+C/z$. The [joint scale inequality](../proofs/Ordowski224FirstSecondPower.lean) gives $H(z+C)^2<Fz^2$. Thus $u=Fz^2$, $g=H(z+C)^2$ give the required bound in the joint tail. The hypotheses of that inequality hold because $F>H>0$ and $z\ge4CF/(F-H)>C$.

Outside the joint tail, fix one power smaller than $z$. For each choice and each parity, absorb its exact correction into the limiting $V$ for the other prime. If its limiting square is above $K$, take the first power of the other prime in each parity for which $V^2>K$. This is the smallest allowable $V$ for that branch. If the limiting square is below $K$ there is no allowable power. Take the largest third-prime bound across these two fixed-power families and the joint tail. This accounts for both parities of both exponents and every candidate with one or both powers below $z$.

Both bound runs agree on 358,408 fixed-power cells and 74,034 eligible $(p,q,K)$ prefixes. Across these cells $p\le1013$, $q\le600217$, $r\le1676234973633$, and $16(p+1)(q+1)(r+1)\le772689717814772898816<2^{70}$.

## The Pell height

With all three bases fixed, the first-power window for $s$ uses
$$W_{e,f}=\frac{16(p+1)(q+1)r}{p q(r+1)}\frac h{h+c}\frac j{j+d}=\frac ND\frac h{h+c}\frac j{j+d}.$$
Use the [adjacent-integer endpoint exclusion](ordowski224-first-third-power.md), now at $Z=2^{447}$. We have $N<2^{70}$ and $C<2^{22}$. For $h,j\ge Z$ the lower scale is $NZ/[D(Z+C)]$. The reciprocal count of the core is at most $2(q+1)/Z$, which gives the numerator $v\le2^{21}$ for the upper offset. The sufficient thresholds $27N^6C$ and $5N^4v$ are below $2^{447}$. The endpoint margins are positive integers whenever the limiting square exceeds $K$. When it is below $K$, the first-power upper window excludes the branch directly. Thus at least one power is below $2^{447}$.

Fix that power. The new limiting numerator is less than $2^{517}$, and the remaining correction and reciprocal-count numerator are at most $2^{21}$. The single-power sufficient thresholds are below $2^{3129}$. It follows that $M=p^e q^f r<2^{447+3129+41}=2^{3617}$. By the [first-power last-prime divisor lemma](../proofs/Ordowski224Corner.lean), $s<2M^2$, and therefore $y=2A(n)-1<2^{10853}$.

## Terminal verification

Given a positive norm point $(x,y)$ on $x^2-Ky^2=4-K$, set $n=x/2$ and test oddness and integrality of both counts. Find and remove the two smallest prime powers using the proved base bounds and require repetition of both. Put $R=n/(p^e q^f)$ and $B=A(p^e)A(q^f)$. The full count must be divisible by $B$. The ordered quotient window additionally requires
$$
(4p^e q^f)^2[(q+2)(q+4)]^2<K B^2[(q+3)(q+5)]^2,
\qquad K B^2<(4p^e q^f)^2.
$$
This uses $s\ge q+4$ and $r\ge q+2$, and the upper scale $V$ above.

For remaining candidates $r s=R$ and $r+s=T=4A(n)/B-R-1$. The [GMP verifier](../experiments/ordowski224_first_third_power.cpp) uses either the exact discriminant $T^2-4R$ or a binary search for the smaller factor with $q<r\le\sqrt R$. The latter uses the decreasing expression $r+R/r$ and compares multiplied integers. Lean checks the comparison and the discriminant identity. Both routes require distinct ordered odd integer factors. An integer pair is reported even if one factor is composite.

The eight half-open shards cover all 628 nonsquare quotients in $[5,656)$. Both GMP runs report 1,787,147 positive norm points, with matching counts and modular coordinate sums at each quotient. Zero prefixes pass the necessary count and quotient windows, and there are zero unresolved cases. The two terminal tests also agree on direct checks with an ordered factor pair, a repeated root, an out-of-order root, and a discriminant failure. The independent Python replay reconstructs the first two primes with SymPy's sieve, product gcds, and the square-unit counting formula. Its two shards independently account for all 1,787,147 points and retain zero candidate prefixes. [Full shard receipt](../checkpoints/ordowski224-first-second-power/full-range.tsv)

~~~bash
source scripts/activate.sh
python3 experiments/ordowski224_first_second_power_bounds.py
python3 experiments/ordowski224_first_second_power_bounds.py --radical-free
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_first_third_power.cpp \
  -lgmpxx -lgmp -o check-repeated
./check-repeated 5 656 10853 3 bands first-second > band.tsv
python3 experiments/ordowski224_first_third_power.py --orbit-seeds --stop-k 656 \
  | ./check-repeated 5 656 10853 3 orbits first-second > orbit.tsv
cmp band.tsv orbit.tsv
python3 experiments/ordowski224_first_second_power_bounds.py --independent-prefix-replay
~~~
