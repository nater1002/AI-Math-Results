# Ordowski's congruence with three distinct prime factors

**Status, 2026-12-02.** The three-prime case has an exhaustive computer-assisted proof. The arithmetic reductions in Sections 2–4 were checked in Lean 4. The finite search and its coverage argument are given below and reproduced by exact Python arithmetic. The unrestricted conjecture remains open. A companion [squarefree four-prime result](ordowski224-squarefree4.md) uses the same quotient bounds.

**Theorem.** For every integer $n>1$ with exactly three distinct prime divisors, let $A(n)=|\{x^2\bmod n:0\le x<n\}|$. Then

$$
 A(n)(A(n)-1)\nmid n^2-1.
$$

The exponents in the prime factorization are arbitrary positive integers. The theorem extends the range of the recent two-prime result in Formal Conjectures PR #8773. The [source record](../references/ordowski224.md) records the literature and public repositories searched for overlapping results.

## 1. Square counts and quotient bounds

For even $n>1$, the divisor in the theorem is even and $n^2-1$ is odd. Henceforth take $n$ odd and assume the divisibility holds, with positive integer quotient $K=(n^2-1)/(A(n)(A(n)-1))$. The original congruence is unchanged by this reformulation because $0,1$ are distinct square residues for $n>1$.

The Chinese remainder theorem gives $A(uv)=A(u)A(v)$ when $u,v$ are coprime. For an odd prime $p$ and $e\ge1$, each nonzero square can be written as $p^{2j}$ times a square unit modulo $p^{e-2j}$, for $0\le j\le\lfloor(e-1)/2\rfloor$. The unit squaring map modulo $p^t$ has kernel $\{1,-1\}$. In fact, of $x-1$ and $x+1$, at most one is divisible by $p$, so $p^t\mid(x-1)(x+1)$ forces $x\equiv\pm1\pmod{p^t}$. Summing the unit image sizes and including zero gives

$$
 2(p+1)A(p^e)=p^{e+1}+c_{p,e},\qquad
 c_{p,e}=\begin{cases}2p+1 & e\text{ odd},\\p+2 & e\text{ even}.\end{cases}
$$

Reduction from modulus $p^e$ to $p^E$ is surjective on squares when $e\ge E$. Also $2A(p^e)\le p^e+1$ by $c_{p,e}\le p^e+p+1$. Thus for an unknown prime $p\ge P$ and any exponent, the ratio $p^e/A(p^e)$ is in $[2P/(P+1),2(P+1)/P]$, with $p^e\ge P$ and $A(p^e)\ge\lfloor(P+1)/2\rfloor$. For fixed $p$ and $e\ge E$, the corresponding bounds are

$$
 \frac{2(p+1)p^E}{p^{E+1}+2p+1}\le\frac{p^e}{A(p^e)}\le\frac{2(p+1)}{p},
 \qquad p^e\ge p^E,\quad A(p^e)\ge A(p^E).
$$

For a cell of factorizations, multiply these bounds for its components, using exact ratios and counts for fixed powers. If the resulting bounds are $L\le n/A(n)\le U$, $A(n)\ge B_0>1$ and $n\ge n_0$, then

$$
 L^2<K<U^2\frac{B_0}{B_0-1}.
$$

The lower inequality follows by comparing $(n^2-1)/(A(A-1))$ to $n^2/A^2$, since $n^2>A$. For the upper inequality, remove the $-1$ from the numerator and use that $A/(A-1)$ decreases in $A>1$.

## 2. Filters on the quotient

If $K=t^2$ with $t\ge3$, then

$$
 (t(2A-1)-2n)(t(2A-1)+2n)=t^2-4.
$$

The second factor is positive, so the first is a positive integer. Consequently the second factor is strictly greater than $4n$, and $K-4>4n$. The search discards a square quotient if $K-4\le4n_0$.

For each $p^E\mid n$, the original equation forces $p\nmid K$, and the identity

$$
 [K(2A-1)]^2-K(K-4)=4Kn^2
$$

forces $D=K(K-4)$ to be a square modulo $p^{2E}$. If $D\ne0$ and $v_p(D)<2E$, the valuation must be even and the unit part must be a square modulo $p$. This follows from equality of the valuations below the modulus and division by $p^{v_p(D)}$. The unit test uses Euler's criterion. These are necessary conditions and retain every solution.

## 3. Eliminate a power when the other factors are fixed

Write $n=mp^e$ and $A(n)=B a$, where $B=A(m)$ and $a=A(p^e)$. Set $v=2(p+1)$ and $c=c_{p,e}$. Multiplying the equation by $v^2$ and using $v a=p^{e+1}+c$ gives

$$
 p^{e+1}\mid C_{p,K,B,c}=v^2+K(Bc)(Bc-v).
$$

Indeed $p^{e+1}\mid p^{2e}$ for $e\ge1$, and reducing the resulting identity modulo $p^{e+1}$ gives the claim. Each parity fixes $c$. In this search the fixed core always has two odd prime factors, so $B\ge2$, $Bc\ge 2(p+2)>v$, and $C>0$. For a given parity only the exponents with $e+1\le v_p(C)$ need an exact test. The code tests successive powers of $p$ up to that bound and checks the original equation on all survivors.

If the *prime* is also unknown and $e=1$, substituting $2a=p+1$ gives a quadratic with coefficients depending on the core and $K$.

$$
 (4m^2-KB^2)p^2-2KB(B-1)p-[4+KB(B-2)]=0.
$$

There is no positive root unless the leading coefficient is positive, in which case there is exactly one. The main run tests it by an integer square root of the discriminant. The cross-check finds the first positive integer at which the quadratic is nonnegative by bisection, then tests for equality.

## 4. Bound the last prime when the core is a range

Let $S=2m/B$ and $r$ be the largest prime. The general quotient bounds imply

$$
 (n/A)^2<K<\left[(n/A)\left(1+\frac{1}{2(A-1)}\right)\right]^2,
 \qquad A=A(n).
$$

For exponent one, $A=B(r+1)/2$ and $n/A=S r/(r+1)$. Because $B\ge2$,

$$
 \frac r{r+1}\left(1+\frac1{B(r+1)-2}\right)\le\frac{Br+1}{B(r+1)}.
$$

Subtract the left from the right to obtain $(B-2)/(B(r+1)(B(r+1)-2))$. This gives a strict lower and upper bound for $K$ by squaring the respective expressions and multiplying by $S^2$. Both bounds increase in $r$. For a core with bounds $L\le m/B\le U$ and $B\ge B_0$, use $2L$ in place of $S$ in the lower bound and $2U,B_0$ in place of $S,B$ in the upper bound.

For exponent $e\ge2$, the last prime satisfies $r\ge7$. Write $\delta=c_{r,e}/r^{e+1}$, so $0\le\delta\le(r+2)/r^3$ and $n/A=S(1+1/r)/(1+\delta)$. The bound on $\delta$ follows from the even formula directly and from $2r+1\le r(r+2)$ in the odd case $e\ge3$. Since $A(r^e)\ge A(r^2)=(r^2-r+2)/2$ and $B\ge2$, we have $r^2\le2(A-1)$. The elementary inequalities

$$
 \left(1+\frac1{r+2}\right)\left(1+\frac{r+2}{r^3}\right)<1+\frac1r,
 \qquad
 \left(1+\frac1r\right)\left(1+\frac1{r^2}\right)<1+\frac1{r-2}
$$

give the two-sided bound

$$
 S^2\left(1+\frac1{r+2}\right)^2<K<S^2\left(1+\frac1{r-2}\right)^2.
$$

For a range of cores, use $2L$ on the left and $2U$ on the right. Both bounds decrease in $r$. For an exact core and $KB^2>4m^2$, define $x>0$ by $S^2(1+1/x)^2=K$. The bounds force $x-2<r<x+2$. The main run finds $\lfloor x\rfloor$ as

$$
 \left\lfloor\frac{4m^2+\sqrt{4m^2KB^2}}{KB^2-4m^2}\right\rfloor,
$$

using an integer square root, which leaves the floor unchanged. The cross-check instead inverts the two original inequalities on integers by bisection. If $KB^2\le4m^2$, there is no higher-power case.

For the bisections on a range of cores, the implementation first compares the limiting square with $K$ to decide whether a finite endpoint exists. To see that the provided finite ceiling is safe, write each limit as $4u^2/w^2$ in its corresponding numerator and denominator. The nonzero difference $4u^2-Kw^2$ has absolute value at least one. At the ceiling $r\ge32u^2+10$, the perturbation of $4u^2$ from a factor $(1+\epsilon)^2$, with $|\epsilon|\le1/(r-2)$, is strictly below one. The code also checks the requested inequality at every bisection ceiling.

## 5. Connecting the exhaustive search to the theorem

Order the primes as $p<q<r$. Start by testing the interval for three unknown primes with lower bounds $P,P+2,P+4$. Starting at $P=385$ the interval and square-quotient filter retain no $K$, so every candidate has $p<385$. For each such prime, partition its exponent domain into some exact exponents and a tail $[E,\infty)$. Do the same for $q$ when its base is assigned. For an unassigned prime, increases in its lower bound tighten the ratio interval and raise the lower bounds for the counts and modulus. The cutoff test is therefore monotone. In particular, checking a terminal cutoff excludes every larger prime, even though the script enumerates only primes below it.

For every remaining pair of first-prime and second-prime cells, hold each possible integer $K$ fixed. Check exact cores as above. For tails, invert the monotone last-prime bounds to obtain windows for $r$ in the exponent-one and exponent-at-least-two cases. When a window is unbounded or too wide, split a core exponent tail into its first exponent and its remaining tail, and repeat. For a fixed set of three bases use the quotient bounds and filters again. Then test the original equation if all exponents are exact, eliminate the lone unknown power by Section 3 if there is one tail, or split one tail and repeat. All refinements cover their parent domains. The program records any cell unfinished at its resource limits and fails if any remain. Thus the limits do not act as hypotheses in the theorem.

In the Cloud laboratory, run `bash scripts/verify_ordowski224.sh`. The public result bundle includes standalone reproduction commands in `VERIFICATION.md`.

The default run verified a first-prime cutoff of 385 and a maximum middle-prime cutoff of 64,513. It processed 7,984 exact-core cells and 9,841 finite last-prime windows, with zero candidate counterexamples and zero unresolved cells. The cross-check used different exponent subdivisions and window sizes, inverted the exact-cell inequalities by bisection, and independently solved a quadratic for each last-power exponent tail. It processed 9,240 exact-core cells and 10,906 finite windows, also with zero candidate counterexamples and zero unresolved cells. All search arithmetic is integer or rational with no numerical tolerance or random seed. Direct residue sets agreed with the square-count formula for the 999 odd moduli from 3 through 1999. The discriminant filter agreed with 2,008 direct tests for small prime-power moduli.

Lean checks the discriminant and affine power obstructions, the first-power quadratic, the square-quotient bound, and both last-prime inequalities in [`proofs/Ordowski224.lean`](../proofs/Ordowski224.lean). The axioms reported are subsets of `propext`, `Classical.choice`, and `Quot.sound`. The proof of the theorem as a whole uses the Python enumeration, the square-count formula above, and the coverage argument in this section.
