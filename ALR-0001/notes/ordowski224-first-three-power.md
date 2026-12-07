# First three repeated primes with a first-power largest prime

This checkpoint treats $n=p^e q^f r^g s$ with ordered odd primes and $e,f,g\ge2$. We exclude every counterexample of this form by a finite reduction and exact Pell replay. [OEIS A000224](https://oeis.org/A000224) · [Related general bound](https://github.com/lefttosolve2/open-math-agents/pull/174977)

## Quotient windows

Put $K=(n^2-1)/(A(n)(A(n)-1))$ for a counterexample, and set
$$
U=\frac{8p^e}{A(p^e)},\qquad V=\frac{4p^e q^f}{A(p^e)A(q^f)}.
$$
At $r$ let $h=r^{g+1}$, with correction $c=r+2$ for even $g$ or $2r+1$ for odd $g$. In either parity $c/h\le(r+2)/r^3$. The odd branch follows from $h\ge r^4$ and $2r+1<r(r+2)$. Since $r\ge7$, the [Lean bound](../proofs/Ordowski224FirstThreePower.lean) gives
$$
\frac{r^g}{2A(r^g)}=\frac{r+1}{r}\frac h{h+c}>\frac{r+3}{r+2}\ge\frac{s+1}{s}.
$$
Thus the product of the last two modulus-to-count ratios exceeds four. With the strict lower quotient inequality, $K>V^2$. The first-power upper window at $s$ gives $K<V^2(1+1/r)^2$. Applying the analogous strict bounds on the ratio for $q^f$, using $q^f/A(q^f)>2$ and $r>q$, gives
$$
U^2<K<U^2(1+1/q)^4.
$$
In particular $K<256(4/3)^2(6/5)^2(8/7)^2=1048576/1225$. The four-factor lower bound is $K>256(p/(p+1))^8>4$. If $p\ge2047$, this lower bound is above 255, and the upper bound $256(1+1/p)^6$ is below 257, leaving only the square 256. The [square-quotient obstruction](ordowski224.md) excludes every square in the entire range, since $4n>K-4$. Thus $p<2047$ and $5\le K\le855$.

## Bound the second and third prime

At fixed $p,K$ and parity, the squared scale $U^2$ is increasing with the first power parameter. Use its limit if that lies below $K$. Otherwise take the last power in the parity for which $U^2<K$, when it exists. Equality with $K$ is impossible by nonsquareness. For the reduced scale coefficients $F<H$, invert $Hq^4<F(q+1)^4$ by integer bisection. The exclusive ceiling $15F/(H-F)$ follows from $(1+1/q)^4\le1+15/q$ for $q\ge1$. The local discriminant condition at exponent at least two is applied at both $p$ and $q$.

For the third-prime cap write $V=(N/D)h/(h+c)\cdot j/(j+d)$ with $N=16(p+1)(q+1)$, $D=pq$, and $h,j$ the two power parameters. Set $F=N^2$ and $H=KD^2$. When $F<H$, the limiting scale suffices for the upper window in $r$. When $F>H$, split the two powers at
$$
z=\max\{c_*d_*,\lceil4CF/(F-H)\rceil\},
\quad c_*=2p+1,\quad d_*=2q+1,\quad C=c_*+d_*+1.
$$
If both powers are at least $z$, the [compound denominator and joint-tail bounds](ordowski224-first-second-power.md) give $V^2>K$. Hence one of the powers is smaller than $z$. Hold that power fixed and use the monotone upper-scale calculation in the other exponent, in each parity. The resulting upper scales all lie below $K$. Invert the upper window in $r$ at these scales by either the integer-square-root formula or bisection.

The [bound generator](../experiments/ordowski224_first_three_power_bounds.py) gives 683 preliminary $(p,K)$ cells and 48,431 $(p,K,q)$ cells with an interval for $r\ge q+2$. Both exact inversion methods give $p\le1523$, $q\le1200403$, $r\le140172696753$ and $K\le742$ in the final cells. [Calculation receipt](../checkpoints/ordowski224-first-three-power/base-bounds.tsv)

Use Python, SymPy and a Mathlib checkout with the versions in the published verification guide. From the private laboratory, activate its environment and set `MATHLIB_CHECKOUT=.lab/mathlib`.

~~~bash
python3 experiments/ordowski224_first_three_power_bounds.py --third
python3 experiments/ordowski224_first_three_power_bounds.py --third --radical-free
repo="$PWD"
(cd "$MATHLIB_CHECKOUT" && lake env lean -DwarningAsError=true "$repo/proofs/Ordowski224FirstThreePower.lean")
~~~

## Bound the three exponents

For the three fixed bases the first-power window at $s$ has scale $2p^e q^f r^g/A(p^e q^f r^g)$, with limiting numerator $N=16(p+1)(q+1)(r+1)<2^{74}$ before fixing any powers. Let $C_0=2r+1$. If all unfixed powers are at least $Z\ge C_0$, the compound denominator is at most $1+7C_0/Z$ by the [three-factor inequality](../proofs/Ordowski224FirstThreePower.lean). When one or two powers remain, use zero for the absent corrections in that inequality. The reciprocal core count is at most $2(r+1)/Z$ as long as at least one power remains unfixed.

Apply the [adjacent endpoint argument](ordowski224-third-power.md) with $C=7C_0<2^{42}$ and $v=2(r+1)<2^{39}$. A limiting square below $K$ excludes the branch by the upper window. Otherwise the nonsquare quotient makes both integer endpoint margins strictly positive. With limiting numerator $N'$, the sufficient thresholds are $27(N')^6C$ and $5(N')^4v$. Hence at least one power is below $2^{491}$. Fix it in the limiting ratio, so its new numerator is below $2^{565}$. Applying the same bounds shows that another is below $2^{3437}$. The new numerator is below $2^{4002}$, so the remaining power is below $2^{24059}$. Each threshold bounds both sufficient quantities and the correction constants. All choices of which power was smaller are allowed at each step.

Therefore the core $M=p^e q^f r^g$ is below $2^{27987}$. The [first-power last-prime divisor bound](../proofs/Ordowski224Corner.lean) gives $s<2M^2$ and $2A(n)-1<2^{83963}$. The height is sufficient after limiting the Pell enumeration to the quotients present in the complete prefix table.

## Complete Pell replay

For any remaining counterexample put $x=2n$, $y=2A(n)-1$, so $x^2-Ky^2=4-K$. Generate the full table of admissible $(K,p,q)$ prefixes with their inclusive caps on $r$. The two inversion methods give the same 48,431 rows, spread over 153 nonsquare quotients. A quotient absent from the table has no admissible pair $(p,q)$ under the proved bounds. Both generators cover every positive solution for the listed quotients with $y<2^{83963}$. The [denominator-band method](ordowski224-pell.md) uses exact continued-fraction coordinates and the generalized Pell orbit method generates points from signed norm-class representatives and a positive unit. The two runs agree in per-quotient counts and modular coordinate sums.

The verifier extracts repeated divisors from the table. For any true counterexample its smallest prime is in the $K$ group and its second prime is in the corresponding $(K,p)$ group. They are the first repeated divisors in those lists for that counterexample. After removing their exact powers it requires the product $B=A(p^e)A(q^f)$ to divide $(y+1)/2$. With $F=(4p^e q^f)^2$ and $H=K B^2$, it requires $F<H$ and $H(q+2)^2<F(q+3)^2$. These follow from $V^2<K<V^2(1+1/r)^2$ and $r\ge q+2$. If a prefix reaches the third-prime step, the verifier inverts the same window, cap checks trial division and reports an unresolved candidate if the cap is inadequate. For a found $r$, the remaining exact powers and first-power count are checked with GMP. In the full replay zero points reached that step.

~~~bash
set -euo pipefail
run=$(mktemp -d)
python3 experiments/ordowski224_first_three_power_bounds.py --prefix-table > "$run/prefix.tsv"
python3 experiments/ordowski224_first_three_power_bounds.py --prefix-table --radical-free > "$run/prefix-bisect.tsv"
cmp "$run/prefix.tsv" "$run/prefix-bisect.tsv"
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_first_third_power.cpp \
  -lgmpxx -lgmp -o "$run/check"
"$run/check" 5 743 83963 2097152 bands first-three "$run/prefix.tsv" > "$run/bands.tsv"
python3 experiments/ordowski224_first_third_power.py --first-k 5 --stop-k 743 \
  --orbit-seeds --quotient-table "$run/prefix-bisect.tsv" \
  | "$run/check" 5 743 83963 2097152 orbits first-three "$run/prefix-bisect.tsv" > "$run/orbits.tsv"
cmp "$run/bands.tsv" "$run/orbits.tsv"
"$run/check" 5 743 83963 2097152 bands first-three-relaxed "$run/prefix.tsv" > "$run/relaxed.tsv"
cmp "$run/bands.tsv" "$run/relaxed.tsv"
~~~

Each of the two main enumerations accounts for 3,018,348 positive points, with zero eligible prefixes and zero unresolved candidates. A third run uses the same quotient set, global prime caps and the geometric square-unit count, and agrees on all counts. [Complete receipt](../checkpoints/ordowski224-first-three-power/full-range.tsv). Lean checks the supporting algebraic inequalities. The reduction and the exhaustive computation together establish the claim, and the full proof remains outside Lean.
