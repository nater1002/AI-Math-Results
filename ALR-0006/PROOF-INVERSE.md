# Inverting the last prime in a quotient interval

This reduction works for any positive quotient $K$. Its current application is the five-prime branch of Ordowski's conjecture with least prime $3$. The Lean theorem `five_with_three_quotient1822` proves that a candidate with second prime $p\ge4687$ must have quotient $1822$ and exponent at least eight at $3$. The two exact searches below exclude $4687\le p<6918$, bringing the L2 cutoff to 4687. The accompanying Lean statements cover the quotient reduction, monotone prime-power ratios and last-prime bounds.

## Recover a last-prime window without imposing a height bound

Let $n=m s^e$, with $s\ge5$ prime, $s\nmid m$, and $C=A(m)\ge3$. Put $V=(2m/C)^2/K$ and $R=\rho(s,e)^2$, with $\rho(s,e)=s^e/(2A(s^e))$. Multiplicativity and the original quotient identity give

$$ 1-\frac1{A(n)}<VR=1-\frac1{A(n)}+\frac1{K A(n)^2}<1. $$

Let $0\le L\le V\le U$ bound the partial product. At exponent one, $R=(s/(s+1))^2$ and $A(n)>Cs/2$, so $VR>1-\delta/s$ for $\delta=2/C<1$. The exact bounds

$$ 1-2/s\le R\le 1-2/(s+2) $$

follow by cross multiplying positive denominators. They imply $U>1$, since $U\le1$ would give $VR\le1-1/s<1-\delta/s$. Combining the bounds with the quotient identity, and using $\delta/s\le2\delta/(s+2)$, gives

$$ 2(U-\delta)<(U-1)(s+2),\qquad (L-1)s<2L. $$

Thus $s>2(U-\delta)/(U-1)-2$. If $L>1$, also $s<2L/(L-1)$.

At exponents at least two, $A(s^e)>s^2/3$, so $VR>1-1/s^2$. The ratio increases with $e$. With $s\ge5$ this gives

$$ 1+2/(s+2)\le\left(\frac{s^2}{s^2-s+2}\right)^2\le R\le(1+1/s)^2\le1+2/(s-1). $$

The polynomial for the first inequality, after clearing denominators, is $3(s-5)^3+29(s-5)^2+77(s-5)+19$. For $U\ge1/2$, the inequality $1/s^2\le2U/((s-1)(s-2))$ then gives $1<U(1+2/(s-2))$. The necessary conditions are

$$ L<1,\qquad 2L<(1-L)(s+2),\qquad (1-U)(s-2)<2U. $$

This gives $s>2L/(1-L)-2$, and $s<2U/(1-U)+2$ if $U<1$. All four endpoints are strict. `Ordowski224LastPrimeWindow.lean` checks these inequalities and the underlying prime-power bounds. `powerRatio_monotone` verifies monotonicity from the original prime-power count.

For a fixed prime prefix and nonsquare integer $K$, the interval method has no exact limit at $V=1$. Every possible limit formed by setting some exponents to infinity is a rational square divided by $K$. A finite partition separating the prefix products from $1$ can be constructed recursively. If the product at all upper limits is below $1$, the whole box is below. If the product at the limits is above $1$, take a finite lower endpoint in each remaining dimension so that their product is already above $1$. The complement is covered by finitely many boxes that each fix at least one more exponent. Induction on the number of varying exponents completes this partition. For the computations, a box is split further only when its last-prime window is too wide for a short verification.

## Reduce the five-prime prefix

In the range $4687\le p<6918$, write $n=3^a p^b q^c r^d s^e$ with $3<p<q<r<s$ prime. By the checked quotient reduction $a\ge8$ and $K=1822$. The discriminant condition leaves $4691,4721$ as the first two admissible primes after the lower endpoint. Put

$$ B=\frac{16384}{9K}(1+1/4691)^2(1+1/4721)^2. $$

The two exact comparisons in the program are $B\le1-4/4691^2$ and $B(1+1/1000003)^4\le1-4/4691^2$. The first contradicts the quotient lower bound when at most two of $b,c,d,e$ are at least two. If there are exactly three repeats and a first-power prime $u$ precedes any repeated prime $v$, their two normalized ratios multiply to less than $\frac{u}{u+1}(1+1/v)<1$. Then the other two repeated factors give the same contradiction. Consequently $b,c,d\ge2$, while $e$ can be one or repeated. The second comparison gives $r<1000003$, since $s>r$ and both ratios are at most $1+1/r$. It gives a bound on the third prime for the prefix enumeration. The last-prime bounds come from inversion.

The prefix count satisfies $C>p^6/27$. Hence $A(n)>2^{60}$ and $2/C<2^{-60}$, checked exactly at $p=4691$. The prefix product has $V\ge1/2$ because the anchor exponent is at least eight and every repeated ratio is greater than one. These are the premises used by the executable inversion.

## Build and verify the finite coverage

The two C++ routes enumerate all admissible triples $(p,q,r)$ below the third-prime bound. For each $a$ cell they initially enclose each repeated ratio by the exponent-two value and its limit. The exact cells use $a=8,\ldots,39$ plus the infinite tail, and $b,c,d\in\{2,3,4\}$ plus their infinite tails. The programs split a tail by taking its first exponent and retaining the rest as a tail. This covers all exponent assignments at every step. The last exponent is tested at one, or within the repeated range split into $2,3,4$ and its tail.

The `inverse` route locates the integers in the last-prime window by the displayed inequalities, and uses the closed-form prime-power count. The `ordered` route uses the valuation-slice count and tests cached primes by independent binary searches on the rounded density endpoints. For cached first powers both endpoints increase, and for cached repeated powers the initial lower bound and upper bound decrease. These monotonicities give the entire interval of eligible cached primes. Above the cache both routes use the proved last-prime inversion. The programs screen by explicit modular identities and use only integer bounds. Outward rounding follows the 6,918 proof.

If a rounded interval cannot decide a cell, the programs emit either a fixed last-prime record or a wider record. The Python verifier reads both complete receipt streams and independently compares exact rationals. It uses the true lower count bound within each exponent cell for fixed last prime. For a wider cell it recomputes the last-prime window at unrounded precision, testing the finite window or splitting a prefix exponent tail again. If all prefix exponents are fixed with last exponent one, the exact positive candidate must solve

$$ (4m^2-KC^2)s^2-2KC(C-1)s-KC(C-2)-4=0. $$

The verifier checks the integer discriminant in that case. For any fixed exponent tuple it can also test the original integer equation directly. Any remaining equation candidate, missing range, or unclosed interval raises an error. The raw receipts can be regenerated, with only aggregate counts retained in Git.

For $4687\le p<6918$ the routes agree on 19,874,598 admissible prefix triples and 602,321,182 prefix-and-anchor cells. They send the same 823,135 fixed last-prime cells and 121,524 wider cells to unrounded verification. All are excluded. The finite search is outside Lean. For the precise ranges and replay, see `checkpoints/ordowski224-quotient1822/inversion.tsv` in the laboratory or `inversion.tsv` in the release.

## An independent count-divisor obstruction at quotient 1822

For any positive integers $n,A$, if $27\mid n$ and $23\mid A$, then $n^2-1\ne1822A(A-1)$. This assertion has an independent, complete Lean proof in `Ordowski224Quotient1822Guard.lean`. Set $x=2n$ and $y=2A-1$. The positive Pell equation has six seeds, checked by the existing denominator-band method. Four of the orbits fail $3\mid x$. On the remaining two, the admissible index phases for $x\equiv0\pmod{27}$ are $\{0,3\}$ and $\{2,5\}$ modulo six. The phases for $y\equiv-1\pmod{46}$ are $\{2\}$ and $\{3\}$ modulo six, respectively. The projected phases are disjoint in each orbit. The complete periods and seed coverage are checked in the kernel. The independent replay recomputes the seed set by both the band algorithm and the generalized Pell method, then checks the two periodic conditions directly.

At $3^a$, the square count obeys $8A(3^a)=3^{a+1}+5$ for even $a$ and $3^{a+1}+7$ for odd $a$. Since $3^{22}\equiv1\pmod{184}$, the residues $5$ and $8$ modulo $22$ force $23\mid A(3^a)$. The proof checks the divisibility at the two endpoint residues and propagates by the period. In each class $a\ge3$. If $3^a\parallel n$, multiplicativity gives $23\mid A(n)$, so quotient 1822 is impossible. The corollary also holds for $a=8$ in every five-prime case of the reduction. It requires no bound on the other primes or their exponents.
