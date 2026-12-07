# Ordowski's congruence with the second and largest primes repeated

Let $A(n)$ count square residues, including zero. For primes $p<q<r<s$ and integers $e,f\ge2$, we exclude $A(n)(A(n)-1)\mid n^2-1$ for $n=pq^e r s^f$. The two first-power primes are $p$ and $r$.

## Bound the four prime bases

As in the [extreme-primes proof](ordowski224-first-last-power.md), exclude even moduli and set $K=(n^2-1)/(A(n)(A(n)-1))$. Apply the higher-power window to $s$ and use $s-2\ge r$. Here the scales are
$$
L=\frac{8p}{A(p)}=\frac{16p}{p+1},\qquad
T=\frac{4p q^e}{A(p)A(q^e)}
  =L\left(1+\frac1q\right)\frac{h}{h+c},\qquad
S=T\frac{r}{r+1},\qquad h=q^{e+1}.
$$
The correction is $c=q+2$ for even $e$ and $c=2q+1$ for odd $e$. The window gives $S^2<K<T^2$. Since $h>qc$, we have $L<T<L(1+1/q)<16$, using $q>p$ in the last step. The general four-factor lower bound gives $K>256(p/(p+1))^8$. Therefore $5\le K\le255$ and $p<2047$ since $256(2047/2048)^8>255$. A square quotient is impossible by the [square-quotient obstruction](ordowski224.md).

The rational square $L^2$ differs from the nonsquare $K$. If $K>L^2$, the inequality $K<L^2(1+1/q)^2$ gives the upper bound on $q$. If $K<L^2$, then $K>S^2>L^2(q/(q+1))^2$ since $r>q$. In both cases solve the strict squared comparison by the integer-square-root or bisection methods. Check the necessary local discriminant conditions with exponent one at $p$ and at least two at $q$.

For fixed $p,q,K$ and exponent parity, write $F=(8p(q+1))^2$ and $H=K(A(p)q)^2$. The limiting value $T^2/K=F/H$ must exceed one. Use the same monotone window calculation as in the [extreme-primes proof](ordowski224-first-last-power.md) with base $q$. At the first parity-eligible power satisfying $T^2>K$, the lower window bounds $r$. The limiting window splits the $r$ range at $\lfloor(H+\sqrt{FH})/(F-H)\rfloor$. Below the split, use the limiting scale to bound $s$. Above the split there are finitely many eligible powers of $q$, determined by the lower window at the first possible $r$ in that range. For each such power use the maximum $r$ to bound $s$ by $s-2<S/(\sqrt K-S)$. The use of composite interval endpoints enlarges the search safely.

The integer-square-root and bisection computations agree on 14,581 third-prime cells and 8,085 fixed powers. The resulting simultaneous upper bounds are
$$
p\le499,\quad q\le22193,\quad r\le312778001,\quad s\le182537563113697894,\qquad
N=16p(q+1)r(s+1)<2^{113}.
$$
The first-power bases satisfy $p<2^9$ and $r<2^{29}$.

## Bound the exponents and verify

For $j=s^{f+1}$ and its correction $d$ we have
$$
\frac{n}{A(n)}=\frac ND\frac{h}{h+c}\frac{j}{j+d},
\qquad D=(p+1)q s(r+1).
$$
The squared integers $N^2$ and $KD^2$ differ by at least one. Also $c+d+1<2^{60}$, $2(\max(q,s)+1)<2^{59}$, and $cd<2^{75}$. Take $Z=2^{288}$. If $h,j\ge Z$, the joint-tail lower bound excludes $N^2>K D^2$ since $4(c+d+1)N^2<Z$ and $cd<Z$. The upper-gap bound excludes $N^2<KD^2$ since $A(n)\ge j/[2(s+1)]$ and $A(n)-1>N^2$. These comparisons use the [joint-tail](../proofs/Ordowski224FirstSecondPower.lean) and [integer upper-gap](../proofs/Ordowski224FirstLastPower.lean) inequalities.

Thus one of $h,j$ is below $Z$. After fixing it the squared limiting numerator is less than $2^{802}$. The same comparisons with the remaining correction exclude a remaining power of at least $2^{864}$. In particular the lower comparison uses $4(c'+1)2^{802}<2^{864}$ for the remaining correction $c'$. For the upper comparison the count from the remaining prime power alone is greater than $2^{864-59}$. Consequently $n<2^{288+864+9+29}=2^{1190}$ and $y=2A(n)-1<2^{1191}$.

The two exact Pell generators agree on counts and coordinate sums for all 238 nonsquare quotients and 89,939 positive Pell points. Only two prefixes satisfy the initial divisibility and mixed-window filters. They have $(K,p,q^e)=(182,5,31^2)$ and $(197,5,13^2)$, with inclusive third-prime bounds 52 and 62. A separate Python replay obtains the very same prefixes and tests each prime in the two intervals by direct division into the remaining factor. Neither interval contains a divisor. There are zero survivors and zero unresolved cases.

Run these commands with Python, SymPy, a C++17 compiler and GMP available. In AI-Math-Lab, first run `source scripts/activate.sh`.

~~~bash
python3 experiments/ordowski224_second_last_power_bounds.py
python3 experiments/ordowski224_second_last_power_bounds.py --radical-free
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_first_third_power.cpp \
  -lgmpxx -lgmp -o check-repeated
./check-repeated 5 256 1191 2097152 bands second-last > band.tsv
python3 experiments/ordowski224_first_third_power.py --orbit-seeds --stop-k 256 \
  | ./check-repeated 5 256 1191 2097152 orbits second-last > orbit.tsv
cmp band.tsv orbit.tsv
python3 experiments/ordowski224_second_last_power_bounds.py --independent-prefix-replay
~~~

[Calculation receipt](../checkpoints/ordowski224-second-last-power/full-range.tsv). The general theorem uses the written finite reduction and the external exact computations. Lean verifies the supporting inequalities cited above.
