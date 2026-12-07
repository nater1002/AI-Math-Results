# Ordowski's congruence with both extreme primes repeated

Let $A(n)$ be the number of square residues modulo $n$, including zero. This proof excludes $A(n)(A(n)-1)\mid n^2-1$ for $n=p^e q r s^f$ with primes $p<q<r<s$ and $e,f\ge2$.

## Integer quotient and first three primes

Exclude even moduli by parity. Assume there is a counterexample and write $K=(n^2-1)/(A(n)(A(n)-1))$. For $h=p^{e+1}$ and its parity correction $c$, define
$$
U=\frac{8p^e}{A(p^e)}=\frac{16(p+1)h}{p(h+c)},\quad
T=U\frac{q}{q+1},\quad S=T\frac{r}{r+1}.
$$
The higher-power window at $s$ gives the strict lower and upper expressions $(S(1+1/(s+2)))^2$ and $(S(1+1/(s-2)))^2$ for $K$. Since $s-2\ge r$, the [mixed-pair bound](../proofs/Ordowski224LargestPower.lean) reduces these to $S^2<K<T^2$. In particular
$$
U^2\left(\frac q{q+1}\right)^4<K<U^2<\frac{4096}{9}.
$$
The four-factor lower ratio and the square-quotient obstruction give $5\le K\le455$, $K$ nonsquare, and $p<2047$, as in the [repeated smallest prime case](ordowski224-smallest-power.md).

For fixed $p,K$ and each exponent parity, choose the first $h$ with $U^2>K$ if its limiting scale exceeds $K$. The resulting lower scale for $U$ gives $q+1<4u/(u-g)$ with integer squared coefficients $u>g$, by Bernoulli's inequality. Apply the necessary local discriminant condition for exponent at least two at $p$ and exponent one at $q$. Also discard $p\mid A(q)$, since $p\mid n$ and $A(q)\mid n^2-1$ would then imply $p\mid n^2-1$.

For fixed $p,q,K$ put $F=(16(p+1)q)^2$ and $H=K[p(q+1)]^2$. The strict upper window $K<T^2$ requires $F>H$. In the given parity take the first $h$ satisfying that window. At this minimal $T$, $T^2(r/(r+1))^2<K$ gives an inclusive upper bound on $r$. For a candidate ratio with integer coefficients $u>g$, the exact endpoint is the floor of $(g+\sqrt{ug})/(u-g)$. Because the quotient is nonsquare, its floor is calculated by integer square root. A radical-free check bisects the strict squared comparison, using the Bernoulli ceiling $r+1<2u/(u-g)$.

## Bound the largest prime

For each fixed $p,q,K$ let $t_\infty$ be the floor of $(H+\sqrt{FH})/(F-H)$. The limit of $S^2$ as $h$ grows is below $K$ for $r\le t_\infty$ and above $K$ for $r\ge t_\infty+1$.

In the first region use the limiting $T$ and the largest allowed $r$, including a composite endpoint if necessary. This gives a rational upper scale $S_0<\sqrt K$. The upper mixed window implies
$$
s-2<\frac{S_0}{\sqrt K-S_0}.
$$
In the second region, set $r_0=\max(q+2,t_\infty+1)$. For each parity, starting at the first admissible $h$ from the $K<T^2$ condition, enumerate powers only while $S(h,r_0)^2<K$. This is a finite initial segment because the limit at $r_0$ exceeds $K$. For each enumerated power, take the largest $r$ within its strict window at that exact $T$ and use the preceding formula for $s$. This covers the entire second region because $S(h,r)$ grows in $r$. When $S_0^2/K=u/g<1$, the exact bound used for $s$ is $2+\lfloor(u+\sqrt{ug})/(g-u)\rfloor$. The separate radical-free replay uses the squared comparison in $s-2$.

Both [bound runs](../experiments/ordowski224_first_last_power_bounds.py) agree on 35,939 third-prime cells and 41,727 fixed powers. The joint maxima are $p\le503$, $q\le334787$, $r\le18639319400$, and $s\le474397246113677915467$. In particular
$$q<2^{19},\qquad r<2^{35},\qquad s<2^{69},\qquad N=16(p+1)qr(s+1)<2^{130}.$$

## Height and exact verification

Fix the four bases. With $j=s^{f+1}$ and its correction $d$, write
$$
\frac{n}{A(n)}=\frac ND\frac{h}{h+c}\frac{j}{j+d},
\qquad D=p s(q+1)(r+1).
$$
Put $F=N^2$ and $H=KD^2$. Since $K$ is nonsquare, the two integers differ by at least one. The corrections satisfy $c+d+1<2^{71}$ and $2(s+1)\le2^{70}$. Take $Z=2^{333}$. If both $h,j\ge Z$ and $F>H$, the [compound denominator](../proofs/Ordowski224FirstThirdPower.lean) and [joint-tail scale](../proofs/Ordowski224FirstSecondPower.lean) give $H(Z+c+d+1)^2<FZ^2$, contradicting $K>(n/A(n))^2$. The required threshold follows from $4(c+d+1)F<2^{333}\le(F-H)Z$, and $cd<2^{81}<Z$. If $F<H$, then $A(n)\ge j/[2(s+1)]$ and $A(n)-1>F$. The exact quotient inequality
$$K<\left(\frac{n}{A(n)}\right)^2\left(1+\frac1{A(n)-1}\right)$$
and the [integer upper gap](../proofs/Ordowski224FirstLastPower.lean) contradict $H\ge F+1$. Thus one power is below $Z$.

Fix that power. The new numerator is below $2^{463}$ and the remaining correction is below $2^{70}$. The same comparisons, with one correction, exclude a remaining power at least $2^{999}$. In the lower-gap branch its square count alone is at least $2^{999-70}=2^{929}$, so its count minus one exceeds the new squared numerator. Therefore $n<2^{333+999+19+35}=2^{1386}$ and $y=2A(n)-1<2^{1387}$.

The [GMP verifier](../experiments/ordowski224_first_third_power.cpp) uses the proved base bounds, checks that the smallest prime repeats and the next two primes are first powers, and applies $S^2<K<T^2$ before third-prime trial. Beyond a trial cap it records an unresolved case. If the last power and its square count remain, the prime-power count formula is affine in the last prime for each parity. The verifier solves for that base by integer division and verifies it by exact repeated division. The orbit route can also filter the required last prime power using GMP's exact perfect-power test. Both routes were tested on positive even and odd exponents and on count, order and exponent failures.

Run these commands with Python, SymPy, a C++17 compiler and GMP available. In AI-Math-Lab, first run `source scripts/activate.sh`.

~~~bash
python3 experiments/ordowski224_first_last_power_bounds.py
python3 experiments/ordowski224_first_last_power_bounds.py --radical-free
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_first_third_power.cpp \
  -lgmpxx -lgmp -o check-repeated
./check-repeated 5 456 1387 2097152 bands first-last > band.tsv
python3 experiments/ordowski224_first_third_power.py --orbit-seeds --stop-k 456 \
  | ./check-repeated 5 456 1387 2097152 orbits first-last > orbit.tsv
cmp band.tsv orbit.tsv
python3 experiments/ordowski224_first_last_power_bounds.py --independent-prefix-replay
~~~

Both exact routes agree over all 432 nonsquare quotients and 170,221 positive Pell points. There are zero surviving prefixes and zero unresolved candidates. A separate Python replay uses another prime table, product gcds and a direct square-unit count, and reaches the same point total and zero qualifying prefixes. The [calculation receipt](../checkpoints/ordowski224-first-last-power/full-range.tsv) records the complete height. The finite reduction and enumeration form a computer-assisted proof. The full theorem and enumeration run outside Lean.
