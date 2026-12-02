# Ordowski's congruence with four prime factors and a repeated largest prime

**Claim.** Let $A(n)$ count the distinct square residues modulo $n$, including zero. For primes $p<q<r<s$ and every integer $e\ge2$,

$$
A(pqrs^e)(A(pqrs^e)-1)\nmid(pqrs^e)^2-1.
$$

Together with the [squarefree case](ordowski224-squarefree4.md), this establishes the same conclusion for every $e\ge1$. The unrestricted conjecture remains open.

## 1. A strict quotient cap when the largest prime is repeated

An even modulus is excluded by parity. For odd $n=pqrs^e$, write $m=pq$, $B=A(m)$, and $b=A(mr)=B(r+1)/2$. The square count is multiplicative by the Chinese remainder theorem. For an odd prime $s$,

$$
2(s+1)A(s^e)=s^{e+1}+c,
\qquad c=\begin{cases}s+2&e\text{ even},\\2s+1&e\text{ odd}.\end{cases}
$$

See the [prime-power derivation and higher-power window](ordowski224.md). If the initial divisibility holds, let $K=(n^2-1)/(A(n)(A(n)-1))$. Put $L=4m/B$ and $T=Lr/(r+1)=2mr/b$. As $e\ge2$ and $s\ge11$, the higher-power window applies and gives

$$
[T(1+1/(s+2))]^2<K<[T(1+1/(s-2))]^2.
$$

Since $s\ge r+2$, the upper expression is at most $L^2$. In particular

$$
L^2\frac{r^2}{(r+1)^2}<K<L^2<256.
$$

The last inequality follows because $m/B$ is the product of two first-power ratios, each below two. The lower bound is greater than $4$, as it is at least $(2(3/2)^3)^2$. If $K$ were a square, the [square-quotient bound](ordowski224.md) would imply $4n<K-4$, inconsistent with $n\ge 3\cdot5\cdot7\cdot11^2$. Thus all possible $K$ are nonsquare integers from 5 to 255. The strict bounds are combined in Lean as `mixed_pair_bounds`.

## 2. Finite cells for the first three primes

For a prefix of the first powers with product $m_0$ and count $B_0=A(m_0)$, leave $t\in\{3,2,1\}$ first powers unspecified. Set $D=(2^{t+1}m_0)^2$. The upper bound implies $KB_0^2<D$, because the unspecified first powers before the mixed pair have ratios less than two. If every unspecified first prime is at least $P$, the lower bound implies

$$
KB_0^2>D\left(\frac P{P+1}\right)^{2t}\ge D\left(1-\frac{2t}{P+1}\right).
$$

For $g=D-KB_0^2>0$, this excludes all $P\ge\lceil 2tD/g\rceil-1$. At the start the bound gives $p<1535$. After assigning $p$ and eliminating impossible quotients, the maximum computed bound is $q<200{,}881$. At each known prime, the discriminant condition from the three-factor work requires $K$ coprime to that prime and $K(K-4)$ a square modulo its square. The minimal valuation test and Euler's criterion give the necessary residue checks implemented in Python. If $\gcd(m,B)>1$, or if $r\equiv -1$ modulo $p$ or $q$, some prime divisor of $n$ divides $A(n)$. This is impossible since $A(n)\mid n^2-1$.

For fixed $(p,q,K)$ put $F=(4m)^2$ and $H=KB^2$. Only $H<F$ is possible. The remaining inequality $Fr^2<H(r+1)^2$ requires $r$ below the positive root

$$
\alpha=\frac{H+\sqrt{F H}}{F-H}.
$$

Because $K$ is nonsquare, $\alpha$ is irrational. Lean checks the Bernoulli tail inequality in `bernoulli_prime_cutoff`. The Python generator obtains the exact exclusive integer bound $\lfloor\alpha\rfloor+1$ via integer square root. The alternate generator uses trial division and bisection with the distinct-odd lower bounds $P,P+2,\ldots$. Their complete cell lists were byte-for-byte identical. The 18,374 cells have a total half-open interval length of 8,857,413,153 and maximum exclusive third-prime endpoint 2,178,360,523. The prime sieve enumerates every odd prime below that endpoint.

## 3. Retain at most four last bases at each exact center

Put $x=B\sqrt K/(4m)$. For a fixed $r$ in its cell, $x(r+1)-r>0$. Inverting the strict higher-power window gives

$$
 \beta-2<s<\beta+2,\qquad \beta=\frac{r}{x(r+1)-r}.
$$

Equivalently, write $U=(2mr)^2$ and $V=Kb^2$. Then $\beta=(U+\sqrt{UV})/(V-U)$. As $K$ is nonsquare, $\beta$ is irrational here. Therefore the four integers $\lfloor\beta\rfloor-1$ through $\lfloor\beta\rfloor+2$ cover the strict window. Keep only odd $s\ge r+2$ and discard composites when they lie within the sieve. Values above the sieve range remain candidates. The verifier treats them with exact arithmetic without assuming an upper bound on primality testing or on $s$.

The primary verifier amortizes the square root by bracketing $x$ per cell with $j/2^{62}\le x<(j+1)/2^{62}$, where $j=\lfloor 2^{62}x\rfloor$ is obtained by GMP square root and integer division. The function $r/(x(r+1)-r)$ decreases in $x$ over the positive denominators. If both dyadic endpoints have positive denominators, integer divisions give lower and upper bounds for $\lfloor\beta\rfloor$. The code scans a superset of the four exact options. When an endpoint is too large, the denominator is nonpositive, or the enclosure would be too wide, it computes the exact center with GMP. The alternate verifier always uses the exact GMP calculation.

The native-width arithmetic is bounded by the checked conditions $p<2^{12}$, $q<2^{18}$, $r<2^{32}$ and $K<2^8$. In particular $b\le2^{59}$ and the constant products modulo $s$ in the next section fit in 128 bits. Signed dyadic denominators and their numerators use fewer than 96 bits. Guards keep short-window endpoint iteration below the largest 64-bit word, and the GMP branch handles larger numbers.

## 4. Eliminate the entire remaining exponent tail

Let $y=s^e$, $v=2(s+1)$, and $T_0=bc$. From the multiplied congruence equation one obtains the [affine obstruction](ordowski224.md)

$$
s^{e+1}\mid C,\quad C=v^2+K T_0(T_0-v)>0.
$$

The positivity follows from $b\ge2$ and $c\ge s+2$. Reducing modulo $s$ gives the cheaper necessary conditions

$$
\begin{aligned}
s&\mid 1+Kb(b-1) &&(e\text{ even}),\\
s&\mid 4+Kb(b-2) &&(e\text{ odd}).
\end{aligned}
$$

In the even case $C\equiv4(1+Kb(b-1))\pmod s$ and $s$ is odd. In the odd case $c\equiv1\pmod s$. The primary verifier starts at $e=2$ or $e=3$ respectively. It checks the successive divisors $s^{e+1}$ for each parity and stops at the first nondivisor or when the divisor exceeds $C$. Any larger exponent would have a divisor that is a multiple of one already ruled out. Every survivor is checked against the original quotient equation. There is no numerical exponent cap.

The alternate verifier uses the same necessary conditions modulo $s$ and solves the original scaled equation as a quadratic in $y=s^e$, with $M=mr$:

$$
\big((vM)^2-K(bs)^2\big)y^2-Kbs(2T_0-v)y-C=0.
$$

Both subtracted coefficients are positive. A nonpositive leading coefficient gives no positive root. Otherwise there is a unique positive root, which is checked for integrality and then for being a power of $s$ of the correct parity with exponent at least two. This alternate terminal test does not use the valuation bound. Lean checks the affine constant specialization, cancellation of four, and quadratic identity in `Ordowski224LargestPower.lean`.

## 5. Results and replay

| Quantity | Primary run | Alternate run |
| --- | ---: | ---: |
| Cells | 18,374 | 18,374 |
| Third-prime entries, counting each cell separately | 516,959,921 | 516,959,921 |
| Third-prime entries after the two gcd exclusions | 512,759,153 | 512,759,153 |
| Candidate last bases | 380,520,060 | 295,615,087 |
| GMP center calculations | 46,441,540 | 512,759,153 |
| Base-parity pairs surviving the test modulo $s$ | 812 | 812 |
| Exponents surviving $s^{e+1}\mid C$ | 0 | — |
| Exact quadratics in $s^e$ tested | — | 812 |
| Integer witnesses | 0 | 0 |

The primary replay took about 41 seconds and the alternate one about four minutes on the laboratory's x86-64 Cloud machine. The two runs share the third-prime sieve, the necessary mod-$s$ condition, and the mathematical quotient and window bounds. They use different first-stage cell generators, different window implementations, and different terminal tests.

From the repository root, use Python 3.12, a C++17 compiler on a 64-bit Linux system, and GMP. Observed resident memory during the alternate search was about 540 MiB. Exact integer arithmetic is used throughout and no seed is needed.

```bash
set -euo pipefail
lab_run=$(mktemp -d)
trap 'rm -rf -- "$lab_run"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_largest_power.cpp \
  -lgmpxx -lgmp -o "$lab_run/check"
python3 experiments/ordowski224_largest_power.py > "$lab_run/cells"
python3 experiments/ordowski224_largest_power.py --cross-check > "$lab_run/cells-cross"
cmp "$lab_run/cells" "$lab_run/cells-cross"
"$lab_run/check" < "$lab_run/cells"
"$lab_run/check" --cross-check < "$lab_run/cells-cross"
```

The companion lemmas compile with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In the Cloud laboratory, run the following commands. In a public checkout set `MATHLIB_CHECKOUT` to that Mathlib checkout with the imported modules available and use it in the `cd` command.

```bash
source scripts/activate.sh
lab_largest_root="$PWD"
(cd .lab/mathlib && lake env lean -DwarningAsError=true "$lab_largest_root/proofs/Ordowski224LargestPower.lean")
```

## Related exponent placements

If exactly one prime is repeated and is neither first nor last in increasing prime order, its first-power predecessor and that repeated prime have a product of modulus-to-count ratios below four. This uses $r<s$ and $s^e/A(s^e)\le 2(s+1)/s$, and is the Lean lemma `neighboring_power_ratio`. The last prime is a first power. Applying the first-power quotient window to it, and using the first-power ratio below two for the remaining factor, gives $K<256$ for these two placements as well. The mixed pair alone does not enumerate those placements. The next search can use this cap with separate bounds for a repeated second or third prime, keeping those branches distinct from the proved largest-prime case.
