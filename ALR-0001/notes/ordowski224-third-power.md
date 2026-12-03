# Ordowski's congruence with the third prime repeated

Let $A(n)$ count distinct square residues, including zero. For $n=pqr^e s$, with primes $p<q<r<s$ and $e\ge2$, the finite reduction and two exact searches establish $A(n)(A(n)-1)\nmid n^2-1$. The result is a computer-assisted proof candidate for review. The existing [public result](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0001-v1.1.0) covers the placement in which only the largest prime can repeat. The [source record](../references/ordowski224.md) gives the original problem and prior work.

## Quotient and prefix bounds

An even modulus is excluded by parity. In the rest of the note assume the divisibility and write $K=(n^2-1)/(A(n)(A(n)-1))$, $m=pq$, $B=A(m)$, and $L=4m/B$. Use the [square-count formula and quotient windows](ordowski224.md). Those windows depend on the exponent and core count. They apply when the singled-out prime lies inside the ordered factorization. A core of three odd prime powers has count at least two. For the higher-power window at $r$, we have $r\ge7$ and $r^2\le2(A(n)-1)$ from $A(r^2)=(r^2-r+2)/2$ and the core count at least two.

The lower higher-power window at $r$ gives

$$
\left[L\frac{s}{s+1}\left(1+\frac{1}{r+2}\right)\right]^2<K.
$$

The factor multiplying $L$ is at least one because $s\ge r+2$. At $s$, the first-power upper window is strictly less than the square of twice the core ratio. The [neighboring-prime ratio bound](ordowski224-largest-power.md) gives $(q/A(q))(r^e/A(r^e))<4$. Thus

$$
L^2<K<\left(\frac{8p}{A(p)}\right)^2<256.
$$

The lower ratio bound in the [three-factor notes](ordowski224.md) gives $K>((3/2)^4)^2>4$. A square quotient would force $4n<K-4$, which is incompatible with $n\ge3\cdot5\cdot7^2\cdot11$. Hence $K$ is a nonsquare integer between 5 and 255 inclusive.

Also $L^2=256(p/(p+1))^2(q/(q+1))^2\ge256(1-4/(p+1))$ by Bernoulli's inequality. For $p\ge1023$ the right side is at least 255, so $p<1023$. With $p$ fixed set $F=(8p)^2$, $H=K A(p)^2$. We require $H<F$ and $Fq^2<H(q+1)^2$. The resulting endpoint is

$$
q<\frac{H+\sqrt{FH}}{F-H}.
$$

For fixed $(p,q,K)$, reset $F=(4m)^2$ and $H=KB^2$. The window at $s$ also implies $K<[L(1+1/r)]^2$, because the repeated prime's positive square-count correction only decreases the core ratio. Together with $L^2<K$ this gives $F<H$ and

$$
r<\frac{F+\sqrt{FH}}{H-F}.
$$

Both endpoints are irrational because $K$ is nonsquare. The exclusive integer cutoff is the floor plus one, computed with integer square root. One can also invert each increasing ratio by bisection. The two generators use separate prime enumeration and discriminant tests. They share the mathematical quotient range and the necessary exclusion $\gcd(m,B)=1$. They generate the same ordered 14,619 cells. The maximum exclusive $r$ endpoint is 456,057,916 and the interval lengths sum to 4,798,521,554 before restricting $r$ to primes.

## Exclude the exponent tail without enumerating the last prime

Set $v=2(r+1)$, $h=r^{e+1}$, and $c_e=r+2$ for even $e$ or $2r+1$ for odd $e$. The first-power window at $s$ is

$$
 \left[W_e\frac{s}{s+1}\right]^2<K<
 \left[W_e\frac{s+1/b_e}{s+1}\right]^2,
 \qquad b_e=B\frac{h+c_e}{v},\quad W_e=\frac{W}{1+c_e/h},\quad
 W=\frac{N}{D}=\frac{4m(r+1)}{Br}.
$$

An eligible cell has $W>\sqrt K$. Let $\beta=\sqrt K/(W-\sqrt K)$, the point where $Ws/(s+1)=\sqrt K$, and set $t=\lfloor\beta\rfloor$. The point is irrational, so the limit lies strictly between these adjacent integer endpoints. Equivalently,

$$
t=\left\lfloor\frac{KD^2+\sqrt{N^2 K D^2}}{N^2-KD^2}\right\rfloor.
$$

For all sufficiently large $e$, the following two rational inequalities exclude all integer $s$:

$$
 K\le\left[\frac{Nh}{D(h+2r+1)}\frac{t+1}{t+2}\right]^2,
 \qquad
 \left[\frac ND\frac{t+v/(Bh)}{t+1}\right]^2\le K.
$$

The first inequality contradicts the lower quotient window for $s\ge t+1$, since $W_e\ge Nh/(D(h+2r+1))$. The second contradicts the upper window for $s\le t$, using $W_e\le W$, $1/b_e\le v/(Bh)\le1$, and the monotonicity of $(s+\epsilon)/(s+1)$ in $s$ for $0\le\epsilon\le1$. Once both tests pass, increasing $h$ only improves the bounds. This handles both parities with a single exponent cutoff.

There is a uniform bound. Write $c=2r+1$. The strictly positive integers

$$
a_0=N^2(t+1)^2-KD^2(t+2)^2,\qquad b_0=KD^2(t+1)^2-N^2t^2
$$

are each at least one. Clearing denominators in the two tests reduces their sufficiency to

$$
 a_0 h^2 \ge KD^2(t+2)^2(2ch+c^2),\qquad
 b_0(Bh)^2 \ge N^2(2tBhv+v^2).
$$

It suffices to have $h\ge3KD^2(t+2)^2c$ and $h\ge N^2(2t+1)v$. These conditions imply $h\ge c$ and $Bh\ge v$, after which the respective right sides are at most $3KD^2(t+2)^2ch$ and $N^2(2t+1)Bhv$. Since $KD^2<N^2$, the formula for $t$ gives $t<2N^2$. Use $t+2\le3N^2$, $2t+1\le5N^2$, $c,v\le3r$, and $N=4pq(r+1)<5r^3$ for $r\ge7$. The required bounds are then below $81\cdot5^6 r^{19}$ and $15\cdot5^4 r^{13}$ respectively. Both are less than $r^{27}$ because $r^8\ge7^8>81\cdot5^6$. Therefore every counterexample in this branch would have **$2\le e\le25$**. The implementation tests for earlier cutoffs using the two endpoint inequalities.

Lean checks that the two integral margins and their stated lower bounds on $h$ imply the cleared endpoint inequalities. For the lower endpoint use `(f, g) = (N²(t+1)², KD²(t+2)²)` in `lower_tail_endpoint_of_margin`. For the upper endpoint use `(f, g, h) = (N², KD²(t+1)², Bh)` in `upper_tail_endpoint_of_margin`. The growth estimate for $r^{27}$ and the full-domain reduction remain in the written proof.

## Exact terminal checks

On a selected shard of primes $r$, test the necessary discriminant condition modulo $r^4$ and discard any $r$ dividing $B$. For each exponent below its certified tail, set $M=mr^e$ and $b_e=A(M)$. Discard $\gcd(b_e,prq)>1$, since a prime dividing both $A(n)$ and $n$ cannot divide $n^2-1$. The [first-power quadratic](ordowski224.md) gives

$$
(4M^2-Kb_e^2)s^2-2Kb_e(b_e-1)s-[4+Kb_e(b_e-2)]=0.
$$

The two subtracted coefficients are positive. If the leading coefficient is nonpositive, there is no positive root. Otherwise use integer square root and exact division to check the unique positive root. An odd integer root at least $r+2$ is checked in the original equation and treated as a survivor even if it is composite. This test imposes no artificial upper bound on $s$.

The Lean kernel checks the reversed mixed-window lower bound and exclusion from a gap between adjacent integer endpoints. The proofs use only `propext`, `Classical.choice`, and `Quot.sound`. The assembly with the arithmetic formulas, uniform exponent cap, enumeration, and finite computation is outside Lean.

## Modular sieve and alternate terminal test

For a given $(p,q,K,r,e)$ put $M=pqr^e$, $b=A(M)$, $a=4M^2-Kb^2$, $d=Kb(b-1)$, and $c=4+Kb(b-2)$. The terminal polynomial is $as^2-2ds-c$. Take an odd sieve prime $\ell<r$. Since $s>r$ is prime, any solution gives a **nonzero** root modulo $\ell$. When $a\equiv0\pmod\ell$, such a root exists exactly when both $d,c$ are zero or both are nonzero modulo $\ell$. When $a\not\equiv0$ and $c\equiv0$, it exists exactly when $d\not\equiv0$. When both $a,c$ are nonzero, it exists exactly when $d^2+ac$ is a square, including zero. Any root in this last branch is nonzero because $c$ is nonzero. Lean checks the completed-square identity over arbitrary commutative rings and the factorization used for the zero-constant branch.

The prime-power square count satisfies $A(r^0)=1$, $A(r)=(r+1)/2$, and

$$
A(r^e)=A(r^{e-2})+\frac{r-1}{2}r^{e-1} \qquad (e\ge2).
$$

This follows by separating the square units from the residues of positive even valuation. It holds modulo $\ell$ even for $r\equiv-1\pmod\ell$, since only division by two is used. For each cell and residue of $r$, precompute a 24-bit mask of exponents that admit a nonzero root. Intersect the masks for all sieve primes. The exact terminal test uses GMP and the positive root $(d+\sqrt{d^2+ac})/a$ when $a>0$. The table self-check tries every nonzero residue of $s$ for every coefficient triple $(K,M,b)$ modulo each primary sieve prime.

The alternate search uses a different set of sieve primes, builds its tables by direct substitution in the original scaled equation, and computes the square counts by summing the unit counts. Its terminal test starts with $f=(2M)^2$, $h=Kb^2$. The first-power window forces $f>h$ and limits $s$ to

$$
\beta-\frac{\beta+1}{b}<s<\beta,\qquad \beta=\frac{h+\sqrt{fh}}{f-h}.
$$

The floor $t=\lfloor\beta\rfloor$ is exact with integer square root, and $\lfloor((b-1)t-1)/b\rfloor+1\le s\le t$. Lean checks the inversion of the ratio window. The alternate program bisects the sign of $4((Ms)^2-1)-K[b(s+1)][b(s+1)-2]$ on that integer interval subject to $s\ge r+2$. The sign has only one change on positive inputs because the quadratic has positive leading coefficient and negative constant. The two programs share the segmented sieve for $r$ and the mathematical bounds. The alternate prefixes come from the bisection generator and agree exactly with those from the radical generator.

## Complete search and replay

The [shard checkpoint](../checkpoints/ordowski224-third-power/full-range.tsv) records 11 contiguous segments per method. The shared odd-only segmented sieve marks multiples of every odd prime up to the square root of the exclusive endpoint, starting no lower than the square of the base prime. Its prime counts on all 22 segments agree with independent exact `sympy.primepi` differences. The counts below include repeated appearances of the same prime in different cells. Terminal tests include cases where the leading coefficient immediately rules out a solution.

| Quantity | Primary | Alternate |
| --- | ---: | ---: |
| Native prime range | $[62,456{,}057{,}916)$ | $[84,456{,}057{,}916)$ |
| Third-prime entries | 308,914,434 | 308,913,708 |
| Entries retaining at least one exponent | 6,940,399 | 4,664,867 |
| Exact terminal tests | 7,231,592 | 4,743,759 |
| Odd integer survivors | 0 | 0 |

Compared with testing every exponent $2\le e\le25$ at all primary entries, the modular masks send 0.098% of the candidate pairs to exact terminal tests. Word-sized arithmetic is used for segment indices and residues of at most 83. Direct residue substitution uses signed 64-bit integers, and all full-sized powers, square counts, interval endpoints, and terminal polynomial values use GMP.

Using Python 3.12.14, the exact run covered cells `[0, 14619)` for third primes in `[3, 100000)`. Counts include the same prime in different cells.

| Quantity | Count |
| --- | ---: |
| Third-prime entries | 20,359,871 |
| Entries passing the discriminant and prefix-count checks | 10,222,293 |
| Exponents examined before their certified tail | 10,399,862 |
| Exact quadratics | 10,358,840 |
| Largest observed starting exponent of a certified tail | 7 |
| Odd integer survivors | 0 |

The Python runs cover third primes below each native starting point. An alternate Python check on $r<1{,}000$ found zero survivors in 3,313,289 sign searches. It uses the uniform exponent cap without early stopping, sums the square-unit counts directly, skips the third-prime and exponent-specific modular filters, and bisects the original scaled equation by sign. Together the ranges exhaust every cell and exclude every $e\ge2$ and every prime $s>r$. The final proof uses the finite computation outside Lean. The full conjecture remains open.

```bash
lab_root="$PWD"
(cd "$MATHLIB_CHECKOUT" && lake env lean -DwarningAsError=true "$lab_root/proofs/Ordowski224ThirdPower.lean")
python3 experiments/ordowski224_third_power.py --cross-check-cells --prime-stop 100000
python3 experiments/ordowski224_third_power_independent.py --prime-stop 1000
```

Replay the native shards from the repository root using the tracked endpoints.

```bash
set -euo pipefail
lab_run=$(mktemp -d)
trap 'rm -rf -- "$lab_run"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_third_power_sieve.cpp \
  -lgmpxx -lgmp -o "$lab_run/check"
PYTHONPATH=experiments python3 -c 'from ordowski224_third_power import cells; [print(*c) for c in cells()]' > "$lab_run/cells"
PYTHONPATH=experiments python3 -c 'from ordowski224_third_power import cells_by_bisection; [print(*c) for c in cells_by_bisection()]' > "$lab_run/cells-cross"
cmp "$lab_run/cells" "$lab_run/cells-cross"
"$lab_run/check" --check-tables
while IFS=$'\t' read -r method start stop _; do
  case "$method" in
    primary) "$lab_run/check" "$start" "$stop" < "$lab_run/cells" ;;
    cross) "$lab_run/check" --cross-check "$start" "$stop" < "$lab_run/cells-cross" ;;
  esac
done < checkpoints/ordowski224-third-power/full-range.tsv
```

The [Pell search](ordowski224-pell.md) checks this exponent placement with a different finite domain.
