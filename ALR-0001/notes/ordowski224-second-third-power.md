# Ordowski's congruence with the second and third primes repeated

Let $A(n)$ count distinct square residues modulo $n$, including zero. The condition $A(n)(A(n)-1)\mid n^2-1$ fails when $n=pq^e r^f s$ for increasing primes $p<q<r<s$ and arbitrary integers $e,f\ge2$. This is a computer-assisted proof. Its finite calculation uses the exact methods of the [first-and-third placement](ordowski224-first-third-power.md) with separate prefix and height bounds.

## Quotient and first two primes

Parity excludes even moduli. For a hypothetical odd counterexample put $K=(n^2-1)/(A(n)(A(n)-1))$ and $L=8p/A(p)=16p/(p+1)$. With $T=4pq^e/(A(p)A(q^e))$, the reversed mixed window at $r^f$ and first-power $s$ gives $T^2<K$. The ratio $q^e/A(q^e)$ exceeds two because $q^e>c_q$, where the parity correction $c_q$ is $q+2$ or $2q+1$ in the prime-power square-count formula. Thus $K>L^2>4$. The first-power upper window and the limiting prime-power ratios give
$$
K<L^2(1+1/q)^2(1+1/r)^2
 \le\left(\frac{16p}{p+1}\frac{p+3}{p+2}\frac{p+5}{p+4}\right)^2<289.
$$
For the last inequality, the difference after clearing denominators in the comparison to 17 is $p^3-9p^2-2p+136$. It is positive at $p=3,5$, and for $p\ge7$ its expansion in $p-7$ has positive coefficients. [Lean quotient bound](../proofs/Ordowski224SecondThirdPower.lean)

The square-quotient obstruction $4n<K-4$ excludes all square $K$ here. For $K\le255$, $L^2<K$ implies $p<511$. For $K\ge257$, note $p(p+3)<(p+1)(p+2)$ and $(p+5)/(p+4)<1+1/p$. Hence $K<256(1+1/p)^2$, and $256(1+1/513)^2<257$ gives $p<513$.

For fixed $p,K$ set $F=(8p)^2$, $H=K A(p)^2$. Then $F<H$, and the upper quotient window gives $F>H(q/(q+1))^4$. Bernoulli gives $q+1<4H/(H-F)$. In computing this bound, skip $p,K$ when the upper window already fails at $q=p+2,r=p+4$, and apply the necessary discriminant condition at $p$. For each remaining prime $q$ apply the discriminant condition at $q^2$. All these restrictions follow from the [general quotient filters](ordowski224.md).

## Third prime and height

Write $h=q^{e+1}$ and $c=q+2$ or $2q+1$ according to parity. Then
$$T=\frac{8p(q+1)}{A(p)q}\frac{h}{h+c},\qquad T^2<K<T^2(1+1/r)^2.$$
In a fixed $p,q,K$ and exponent parity, take the first power satisfying $K<T^2(1+1/(q+2))^2$, since $r\ge q+2$. A parity that fails this inequality even at its limit is excluded. If the limiting $T^2$ is below $K$, it provides an upper scale for inverting the strict window at $r$. If the limiting $T^2$ is above $K$, use the last power in the parity with $T^2<K$. Equality of the rational squared limit and $K$ is impossible. Both searches for the first or last power use exact integer comparisons and multiply by $q^2$ at each step. For either choice of upper scale, the same radical or bisection procedure as in the first-and-third proof yields the inclusive upper bound on $r$.

The [bound generator](../experiments/ordowski224_second_third_power_bounds.py) obtains 15,777 surviving prefix and parity cells in both calculations. The joint bounds are $p\le499$, $q\le44381$, $r\le43905261$ and $N=8p(q+1)(r+1)\le852837476780160<2^{50}$. The scale for the last first-power prime is
$$W_{e,f}=\frac{N}{A(p)qr}\frac{h}{h+c}\frac{j}{j+d},\qquad j=r^{f+1},$$
where $d$ is the correction at $r^f$. We have $C=(2q+1)+(2r+1)+1<2^{28}$ and $v=2(r+1)\le2^{27}$. Take $Z=2^{333}$, which exceeds $27N^6 C$, $5N^4v$, and $(2q+1)(2r+1)$. The first-and-third endpoint argument applied to this scale again excludes $h,j\ge Z$. Fix the smaller power. The new limiting numerator is below $2^{383}$, so both single-correction thresholds are below $2^{2331}$. Consequently the core $M=pq^e r^f$ is below $2^{9+333+2331}=2^{2673}$. The last-prime divisor bound $s<2M^2$ gives $y=2A(n)-1<4M^3<2^{8021}$.

## Full calculation

The [GMP verifier](../experiments/ordowski224_first_third_power.cpp) selects this exponent placement with the final argument. It requires that the smallest prime occur exactly once, strips the full power of the second prime with exponent at least two, and uses the corresponding count and quotient window. Its two Pell generators agree on counts and coordinate sums for each of the 270 nonsquare quotients. Both cover 670,223 points at the full height. Zero entries reach the third-prime trial, and zero cases remain unresolved. The separate Python replay uses an independently generated prime list, prime-product gcds, and the square-unit sum for the repeated second prime. It agrees on 670,223 points and zero qualifying prefixes. [Exact receipt](../checkpoints/ordowski224-second-third-power/full-range.tsv)

~~~bash
source scripts/activate.sh
python3 experiments/ordowski224_second_third_power_bounds.py
python3 experiments/ordowski224_second_third_power_bounds.py --radical-free
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_first_third_power.cpp \
  -lgmpxx -lgmp -o check-repeated
./check-repeated 5 289 8021 2097152 bands second-third > band.tsv
python3 experiments/ordowski224_first_third_power.py --orbit-seeds --stop-k 289 \
  | ./check-repeated 5 289 8021 2097152 orbits second-third > orbit.tsv
cmp band.tsv orbit.tsv
python3 experiments/ordowski224_second_third_power_bounds.py --independent-prefix-replay
~~~

The finite bounds and executable coverage are outside Lean. Prior work supplies a general four-prime bound and Pell reduction with a separate finite exclusion step. Targeted searches did not locate a complete exclusion for the two interior repeated primes. [Original problem](https://oeis.org/A000224) · [Prior four-prime bound](https://github.com/lefttosolve2/open-math-agents/pull/174977)
