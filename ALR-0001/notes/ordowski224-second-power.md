# Ordowski's congruence with the second prime repeated

Write $A(n)$ for the number of square residues modulo $n$, including zero. This note gives a finite reduction for $n=pq^e rs$ with primes $p<q<r<s$ and $e\ge2$. The terminal search covers a bounded portion of the resulting cells. See the [sources](../references/ordowski224.md) and the [third-prime proof candidate](ordowski224-third-power.md) for context.

## Bound the first two primes

Parity excludes even $n$. For a hypothetical odd counterexample set $K=(n^2-1)/(A(n)(A(n)-1))$, $a=A(p)=(p+1)/2$, and $L=8p/a$. Pair the first-power $p$ with the larger repeated $q$. Their product of modulus-to-count ratios is below four by the [neighboring-prime bound](ordowski224-largest-power.md). The first-power upper window at $s$, together with $r/A(r)<2$, gives $K<256$. The ratio lower bound gives $K>((3/2)^4)^2>4$. The square-quotient obstruction $4n<K-4$ excludes square $K$ in this range. Also, all four prime-power ratios are at least $2p/(p+1)$ by the [general square-count bounds](ordowski224.md). Hence

$$
 K>256\left(\frac{p}{p+1}\right)^8\ge256\left(1-\frac8{p+1}\right).
$$

This gives $p<2047$. The nonsquare condition rules out equality $K=L^2$.

* If $K<L^2$ and $q\ge7$, apply the higher-power lower window at $q$. The $q=5$ case is treated separately below.
* If $K>L^2$, the first-power upper window at $s$ gives $K<[L(1+1/q)]^2$. With $F=(8p)^2$ and $H=Ka^2$, solving the strict inequality gives $q<(F+\sqrt{FH})/(H-F)$.

For $q\ge7$, the lower inequality in the first branch is

$$
  \left[L\frac{r}{r+1}\frac{s}{s+1}\left(1+\frac1{q+2}\right)\right]^2<K.
$$

Since $r\ge q+2$, this implies $[Ls/(s+1)]^2<K$ and $s<(H+\sqrt{FH})/(F-H)$. In particular $q\le s-4$. The formulas give exact exclusive integer endpoints using integer square root because $K$ is nonsquare.

## Bound the third prime and then all exponents

Put $h=q^{e+1}$, $c=q+2$ for even $e$ or $2q+1$ for odd $e$, and $V_e=L(1+1/q)h/(h+c)$. The square-count formula and the first-power window at $s$ imply

$$
\left[V_e\frac r{r+1}\frac s{s+1}\right]^2<K<V_e^2.
$$

In each parity $V_e$ increases with $e$. Let $F=(8p(q+1))^2$ and $H=K(aq)^2$ for this paragraph. If $F\le H$, no exponent can meet the upper window. Otherwise $K<V_e^2$ holds precisely for $h>c(H+\sqrt{FH})/(F-H)$. Find the first allowed power in the parity by exact integer comparison. For that power set $U=Fh^2$, $G=H(h+c)^2$. Every admissible $r$ in this parity then satisfies

$$
 U\left(\frac r{r+1}\frac{r+2}{r+3}\right)^2<G,
$$

using $s\ge r+2$. Bernoulli's inequality gives $r+1<4U/(U-G)$ from the weaker fourth-power bound. The verifier bisects the stronger increasing inequality below that finite endpoint and takes the larger of the two parity cutoffs. Lean checks the monotonicity of $h/(h+c)$ and the bound from $s\ge r+2$.

For $q=5$ and $r\ge11$, the factor $V_e/L$ is at least $(6/5)/(1+7/125)=25/22$ and $r/(r+1)\ge11/12$. For $q=5$, $r=7$, and $e\ge3$, it is at least $(6/5)/(1+11/625)=125/106$ and $r/(r+1)=7/8$. In both cases the product exceeds one. The lower window in this section therefore implies $[Ls/(s+1)]^2<K$, as required for the small-$K$ branch. The remaining tuple $(p,q,r,e)=(3,5,7,2)$ has fixed core modulus 525 and fixed square count 88. Write $d=(s+1)/2$. Then $d\mid A(n)$ and $s\equiv-1\pmod d$ force $d\mid 525^2-1$. This leaves exactly 13 possible $s>7$ of the form $2d-1$, even when composites are retained. Checking the original divisibility on those 13 values excludes this tuple separately.

With $p,q,r,K$ fixed, the proof for a repeated third prime applies its last-prime quadratic and adjacent-integer gap argument with repeated base $q$ and fixed first-power prefix $pr$. If the limiting scale does not exceed $\sqrt K$, the first-power upper window excludes the tuple. Otherwise its limiting center is irrational, and the same explicit sufficient bounds on $h$ close both parities. No fixed experimental cap on $e$ or $s$ is imposed within a scanned cell.

## Exact runs and restart

The generator produces 22,050 cells after the necessary discriminant filter at $p$ modulo $p^2$ and at $q$ modulo $q^4$. The maximum exclusive endpoint for $r$ is 625,556,003. The sum of cell interval lengths before restricting $r$ to primes is 1,747,195,433. In selected intervals the verifier uses exact integers and filters by the discriminant at $r$ modulo $r^2$ and by the necessary coprimality of $n$ and $A(n)$. A positive odd integer root larger than $r$ is counted as a survivor even without checking primality.

| Range for $r$ | Prime entries across cells | Terminal quadratics | Largest certified exponent tail start | Survivors |
| --- | ---: | ---: | ---: | ---: |
| $[3,10{,}000)$ | 3,659,278 | 1,154,796 | 14 | 0 |
| $[10{,}000,100{,}000)$ | 17,050,394 | 5,773,324 | 10 | 0 |

These results include all exponents and every possible last prime for the stated $r$ ranges. The exceptional 13 last-base tests are separate from the table. The two new Lean lemmas use only `propext`, `Classical.choice`, and `Quot.sound`. The [Pell reduction and exact searches](ordowski224-pell.md) cover the remaining range and independently check the low range.

```bash
lab_root="$PWD"
(cd "$MATHLIB_CHECKOUT" && lake env lean -DwarningAsError=true "$lab_root/proofs/Ordowski224SecondPower.lean")
python3 experiments/ordowski224_second_power.py --prime-stop 10000
python3 experiments/ordowski224_second_power.py --prime-start 10000 --prime-stop 100000
```
