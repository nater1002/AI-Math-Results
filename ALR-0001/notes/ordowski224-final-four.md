# The three remaining four-prime exponent placements

Let $A(n)$ count square residues including zero. For increasing primes $p<q<r<s$, this proof excludes solutions to $A(n)(A(n)-1)\mid n^2-1$ in these placements:

| Run | Factorization | Exponents |
| --- | --- | --- |
| second | $p^a q r^c s^d$ | $a,c,d\ge2$ |
| third | $p^a q^b r s^d$ | $a,b,d\ge2$ |
| all | $p^a q^b r^c s^d$ | $a,b,c,d\ge2$ |

Together with the earlier thirteen placements, these exhaust all four-prime factorizations. The proof uses exact integer computations outside Lean and the deductions below. [Original problem](https://oeis.org/A000224) · [General four-prime bound and separate exclusion](https://github.com/lefttosolve2/open-math-agents/pull/174977)

## Quotient windows

Parity excludes even $n$. For an odd counterexample set $K=(n^2-1)/(A(n)(A(n)-1))$. At a repeated prime $t$ write
$$
f_t=\frac{t^j}{2A(t^j)}=\frac{t+1}{t}\frac{h}{h+c_t},\quad
h=t^{j+1},\quad
c_t=\begin{cases}t+2 & j\text{ even},\\ 2t+1 & j\text{ odd}.\end{cases}
$$
Then $1<f_t<1+1/t$. For a first-power prime put $f_t=t/(t+1)$. Put $U=16f_p$, $T=Uf_q$ and $S=Tf_r$. The [higher-power window](ordowski224-largest-power.md) at the repeated $s$ gives $S^2<K<S^2(1+1/(s-2))^2$.

If the first-power prime $t$ is $q$ or $r$, then $s-2\ge t$, so its factor $t/(t+1)$ cancels the upper inflation $1+1/(s-2)$ up to equality. This gives $K<256(4/3)^2(6/5)^2<656$ in both placements. In the all-repeat case, $K>256$ and $K<256(4/3)^2(6/5)^2(8/7)^2(10/9)^2<1058$. In each placement $K>256(p/(p+1))^8>4$. For $p\ge2047$ in either placement with a first power, the lower bound exceeds 255 and the upper bound $256(1+1/p)^4$ is less than 257. For $p\ge4095$ in the all-repeat placement, the upper bound $256(1+1/p)^8$ is less than 257. The [square-quotient obstruction](ordowski224.md) rules out squares throughout the stated ranges since $4n>K-4$. These give the ranges in the generator.

For bounding $q$ and $r$, the following strict windows use the same cancellation and $q<r\le s-2$. The lower bounds also follow from $K>(n/A(n))^2$ and $f_t>1$ at every repeated prime.

| Placement | Second base window | Third base window |
| --- | --- | --- |
| second | $U^2(q/(q+1))^2<K<U^2(1+1/q)^2$ | $T^2<K<T^2(1+1/r)^4$ |
| third | $U^2(q/(q+1))^2<K<U^2(1+1/q)^2$ | $T^2(r/(r+1))^2<K<T^2$ |
| all | $U^2<K<U^2(1+1/q)^6$ | $T^2<K<T^2(1+1/r)^4$ |

Apply the necessary local discriminant condition for the appropriate exponent at $p,q$. In the second placement also require $p\nmid(q+1)/2$, since $p\mid n$ and $A(q)\mid n^2-1$. Each bound on a base is found by inverting the indicated strictly monotone rational window.

## Control a prefix over all exponent choices

For fixed prefix bases and partially fixed powers write the squared scale relative to $K$ in the form
$$
\frac{F}{H}\prod_i (1+c_i/h_i)^{-2}
$$
with positive integers $F,H$. They are unequal since $K$ is nonsquare. We need upper comparison scales below one, or lower comparison scales above one. When $F<H$ the limit $F/H$ is an upper comparison scale for the whole family. With a single unfixed power and $F>H$, use the last eligible power below one, or the first eligible power above one, separately for each parity. Within a parity the expression strictly increases with $h$.

For multiple powers with $F>H$, take $C=(2^m-1)(2t_{\max}+1)$, where $m$ powers remain and $t_{\max}$ bounds their bases. When all $h_i\ge Z\ge 2t_{\max}+1$, expanding the product gives $\prod_i(1+c_i/h_i)\le1+C/Z$. For $Z=\lceil4CF/(F-H)\rceil$, the [joint-tail inequality](../proofs/Ordowski224FirstSecondPower.lean) gives $H(Z+C)^2<FZ^2$. This excludes the joint tail when seeking an upper scale below one and provides its lower comparison scale otherwise. All other choices fix at least one power $h_i<Z$. Enumerate each such power in its two parity classes and recurse on the remaining powers. The recursion terminates with fewer unfixed powers. Duplicating branches where two powers are small is harmless. This is the comparison used in all second- and third-base inversions.

## Bound the largest prime by splitting at the third-base endpoint

Fix $p,q,K$, allow $r$ to range in its bounded interval, and retain the family of possible $T$ scales. The following argument avoids enumerating the entire third-prime interval. Each recursive step treats some fixed powers and a limiting scale $T_0$ for the rest.

* If $r$ is first power, the window requires $T^2>K$. A limiting $T_0^2<K$ excludes the branch. Otherwise let $\theta=\sqrt K/(T_0-\sqrt K)$ and $t=\lfloor\theta\rfloor$. For $r\le t$, use $S_0=T_0 r_0/(r_0+1)<\sqrt K$ with $r_0$ the largest allowed $r$ in this region. It gives $s-2<S_0/(\sqrt K-S_0)$. For $r\ge r_1=\max(q+2,t+1)$, the limiting comparison $T_0 r_1/(r_1+1)>\sqrt K$ is strict. If that region is nonempty, the joint-tail inequality there rules out all large unfixed powers. In the other branches fix a small power and recurse on this restricted region.
* If $r$ is repeated, the window requires $T^2<K$. A limiting $T_0^2>K$ again excludes a joint tail, leaving recursive small-power branches. For $T_0^2<K$ set $\theta=T_0/(\sqrt K-T_0)$ and $t=\lfloor\theta\rfloor$. For $r\ge t+1$, the upper comparison $T_0(1+1/r_0)<\sqrt K$ at the smallest allowed $r_0$ bounds $s-2$. For $r\le t-2$, use the [strict normalized lower bound](../proofs/Ordowski224FirstThreePower.lean) $f_r>1+1/(r+2)$, valid since $r\ge7$. At the largest possible $r_1$ in this region, $T_0(1+1/(r_1+2))>\sqrt K$. Thus the joint tail is excluded at that endpoint. The other branches fix a small power and recurse on the lower region. For the two possible middle values $r=t-1,t$, test primality and the local discriminant condition, then apply the prefix comparison to the whole $S$ family with the prime $r$ fixed.

All comparisons use positive integer numerators and denominators of squared scales. The centers are irrational because $K$ is nonsquare. If the squared relative scale is $F/H<1$, the floor for the upper inflation $1+1/z$ is $\lfloor(F+\sqrt{FH})/(H-F)\rfloor$. The case $F>H$ uses the swapped coefficients for the lower ratio $z/(z+1)$. Integer square root and bisection on the strict squared inequality give byte-identical full tables. Neither calculation uses floating point.

## Bound the powers and replay the Pell search

For each fixed set of four bases let $N/D$ be the limiting scale of $n/A(n)$, and denote its squared coefficients relative to $K$ by $F=N^2$ and $H=KD^2$. Whenever a power is fixed in a branch, absorb its exact factor into the scale before applying the same argument to the remaining powers. If all remaining power parameters satisfy $h_i\ge Z$ and $F>H$, the joint inequality contradicts $K>(n/A(n))^2$ for $Z\ge4CF$. If $F<H$, the [integer upper gap](../proofs/Ordowski224FirstLastPower.lean) contradicts the upper inequality
$$
K< (n/A(n))^2(1+1/(A(n)-1))
$$
once $A(n)-1>F$. The count of any unfixed prime power gives $A(n)\ge Z/[2(s+1)]$. Thus each stage forces at least one power below its common cutoff. If the current numerator is less than $2^b$, take $Z=2^{2b+c+2}$ with $C<2^c$ and $2(s+1)<2^c$. Fixing a power below $Z$ multiplies the numerator by less than $Z$. In each placement the bounds below use its initial numerator cap and correction cap; the cutoff is iterated for every possible order of the fixed powers.

| Run | Prefix rows | $N$ below | $C$ below | Successive cutoff exponents | $y=2A(n)-1$ below |
| --- | ---: | ---: | ---: | --- | ---: |
| second | 61,149 | $2^{127}$ | $2^{71}$ | $327,981,2943$ | $2^{4272}$ |
| third | 45,880 | $2^{149}$ | $2^{84}$ | $384,1152,3456$ | $2^{5033}$ |
| all | 96,599 | $2^{144}$ | $2^{82}$ | $372,1116,3348,10044$ | $2^{14881}$ |

The bound on $y$ uses $A(n)\le n$ and also includes the first-power factor when present. With $x=2n$ the equation is $x^2-Ky^2=4-K$. Use the denominator-band and signed-unit-orbit methods from the [Pell reduction](ordowski224-pell.md). Each search only needs quotients present in the complete prefix tables. For a true counterexample its two smallest prime factors must occur in the associated table, and they are the least admissible divisors. Require the product of their square counts to divide $(y+1)/2$, and apply the corresponding third-base window. The exact last-prime count and factor reconstruction reject any remaining candidates.

| Placement | Quotients | Positive Pell points | Prefixes | Survivors or unresolved |
| --- | ---: | ---: | ---: | ---: |
| second | 100 | 107,234 | 64 | 0 |
| third | 110 | 131,099 | 0 | 0 |
| all | 205 | 702,632 | 0 | 0 |

The two enumerators agree on counts and modular coordinate sums at each quotient. The independent Python replay uses prime-product gcds, direct square-unit counts and exact interval inversion. For the second placement its 64 prefixes occur at $K=295,318,337,362$, with inclusive third-prime caps at most $54,28,38,16$, respectively. None has a third-prime divisor in its admissible interval. The other two placements retain no prefixes. [Bound receipt](../checkpoints/ordowski224-final-four/base-bounds.tsv) · [Sharded replay receipt](../checkpoints/ordowski224-final-four/full-range.tsv)

~~~bash
set -euo pipefail
run=$(mktemp -d)
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_first_third_power.cpp \
  -lgmpxx -lgmp -o "$run/check"
for spec in 'second 527 4272 second-simple' 'third 653 5033 third-simple' 'all 1058 14881 all-repeat'; do
  read -r mode stop bits placement <<< "$spec"
  python3 experiments/ordowski224_final_four_bounds.py "$mode" --bounds-table > "$run/$mode.bounds"
  python3 experiments/ordowski224_final_four_bounds.py "$mode" --bounds-table --radical-free > "$run/$mode.bisect"
  cmp "$run/$mode.bounds" "$run/$mode.bisect"
  cut -f 1-4 "$run/$mode.bounds" > "$run/$mode.prefix"
  "$run/check" 5 "$stop" "$bits" 2097152 bands "$placement" "$run/$mode.prefix" > "$run/$mode.band"
  python3 experiments/ordowski224_first_third_power.py --first-k 5 --stop-k "$stop" \
    --orbit-seeds --quotient-table "$run/$mode.prefix" \
    | "$run/check" 5 "$stop" "$bits" 2097152 orbits "$placement" "$run/$mode.prefix" > "$run/$mode.orbit"
  cmp "$run/$mode.band" "$run/$mode.orbit"
  python3 experiments/ordowski224_final_four_replay.py "$mode" "$run/$mode.prefix" "$bits"
done
~~~

The C++ and Python verification for this classification is outside Lean. The [Lean certificate prototype](ordowski224-pell-certificate.md) proves generic orbit and checked-shard coverage and validates example shards. The large classification tables have not been replayed by that checker.
