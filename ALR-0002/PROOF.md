# Cancellation between first powers and higher powers in Ordowski's congruence

Let $n=\prod_{i=1}^r p_i^{e_i}$, with distinct primes $p_i\ge5$, positive exponents and $r\ge2$. Partition the factors into singletons and pairs $u,v^e$ with $e\ge2$ and $u$ at exponent one. Let $A=A(n)$ count all square residues, including zero. Assign errors
$$
\varepsilon(p^e)=1/p,\qquad
\varepsilon(u,v^e)=\frac{|u-v|}{v(u+1)}+\frac{2}{v^2}.
$$
If $E$ is their sum, then
$$
(4^r+1)(2E+1/A)\le1 \quad\Longrightarrow\quad A(A-1)\nmid n^2-1.
$$
There is no restriction on the relative order of the primes in a pair. The theorem Ordowski224.paired_density_exclusion starts from pairwise coprime blocks and the original finite-set square count.

## Local cancellation

For an odd prime, $\rho(p,e)=p^e/(2A(p^e))$. The first-power formula gives $\rho(u,1)=u/(u+1)$, and the higher-power formula gives
$$
\rho(v,e)=\frac{1+1/v}{1+\delta/v^{e+1}},\qquad
\delta=\begin{cases}v+2 & e\ \text{even},\\2v+1 & e\ \text{odd}.\end{cases}
$$
For $e\ge2$, $0\le\delta/v^{e+1}\le(v+2)/v^3\le2/v^2$. For odd $e\ge3$ the upper bound follows from $2v+1\le v(v+2)$. The normalized ratio for one pair is
$$
\rho(u,1)\rho(v,e)
=\frac{1+(u-v)/(v(u+1))}{1+\delta/v^{e+1}}.
$$
Writing this as $1+(g-c)/(1+c)$ gives $1-\varepsilon\le\rho(u,1)\rho(v,e)\le1+\varepsilon$. The singleton bound follows from $1-1/p\le\rho(p,e)\le1+1/p$. Thus the error of a pair of close primes is quadratic in the inverse prime size. The first-order terms cancel even if the repeated prime is the smaller of the pair.

## Proof of exclusion

Put $B=4^r$, and let $Z$ be the product of the normalized block ratios. Multiplicativity gives $n/A=2^r Z$. The error-budget hypothesis ensures $0\le 2E<1$. By induction, $\prod(1-\varepsilon)\ge1-\sum\varepsilon$ for the present nonnegative factors. Applying this to two copies of the blocks gives
$$
1-2E\le Z^2,\qquad (1-2E)Z^2\le1.
$$
The upper bound uses $(1-\varepsilon)z\le1-\varepsilon^2\le1$ for each ratio $z$. If the quotient $K$ is integral, $1<A\le n<n^2$ gives
$$BZ^2<K<\frac{BZ^2}{1-1/A}.$$
Since $(1-2E)(1-1/A)\ge1-2E-1/A$, the budget gives $B-1<K<B+1$. Thus $K=B$. Write $t=2^r$. The quotient equation then gives
$$\big(t(2A-1)-2n\big)\big(t(2A-1)+2n\big)=t^2-4.$$
Since $t>2$, the first factor is a positive integer and the second exceeds $4n$. This contradicts $n\ge5^r>t^2$.

## Explicit cutoff for close pairs

Let $P\ge5$ be the least prime, let $m$ pairs have gaps at most $D$, and let $s=r-2m$ factors be singletons. Then
$$E\le s/P+m(D+2)/P^2,\qquad 1/A\le4/P^2.$$
For the count bound, reduction modulo $p$ sends square residues at $p^e$ onto the square residues at $p$. Apply $A(p^e)\ge(p+1)/2$ to two factors. It is sufficient that
$$P^2\ \ge\ (4^r+1)\big(2sP+2m(D+2)+4\big).$$

| Prime factors $r$ | Pairs $m$ | Gap $D$ | Least integer $P$ satisfying the inequality | Previous unconditional cutoff for this factor count |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 2 | 2 | 2,060 | 10,250 |
| 5 | 2 | 20 | 2,096 | 10,250 |
| 6 | 3 | 2 | 339 | 49,164 |
| 6 | 3 | 20 | 747 | 49,164 |
| 10 | 5 | 20 | 15,326 | 20,971,540 |

The new cutoff applies only to moduli admitting the stated pairs. The old cutoff applies to every exponent pattern. For fixed gap $D$ and a complete pairing of an even number of prime factors, the new cutoff grows on the order of $2^r\sqrt{r(D+2)}$. The largest prime and the exponents have no upper bounds. The exact-error criterion also allows arbitrary gaps. Moduli with small primes or with no suitable pairing may remain.

The Lean theorem covers the budget condition. The displayed cutoff is a written corollary, and the example thresholds can be reproduced by integer-only code. Priority and independent human review remain unconfirmed.
