# Exact Pell-orbit exclusions for four Ordowski quotients

For positive integers $n,A$ with $9\mid n$ and $2\mid A$, the equation $n^2-1=1786A(A-1)$ has no solution. This applies whenever the exponent of $3$ in $n$ is exactly five and $A=A(n)$, the number of square residues including zero. Three more quotient exclusions use the same orbit argument. If $n=3^a p^b q^c r^d s^e$ for distinct primes $3<p<q<r<s$ and positive exponents, then $p\ge9{,}371$ implies $A(n)(A(n)-1)\nmid n^2-1$. Lean checks these statements, including the bounds and the exact square count.

## Reduction to positive norm points

Put $x=2n$, $y=2A-1$. Both are positive. Completing the square gives

$$ x^2-1786y^2=-1782, \qquad x\equiv0\pmod9, \qquad y\equiv3\pmod4. $$

Take the positive norm-one unit $u+v\sqrt{1786}$ with $u=78064935471648262925$ and $v=1847205775499723178$. Advancing multiplies by this unit, sending $(x,y)$ to $(ux+1786vy,vx+uy)$. For a positive norm point, the inverse step preserves $y>0$ since $(uy-vx)(uy+vx)=y^2+1782v^2>0$. If the inverse first coordinate is positive, the inverse second coordinate also decreases. Indeed $ux>1786vy$ then gives $uvx>(u^2-1)y>u(u-1)y$. Thus every positive point is a forward iterate of a seed, which has $ux\le1786vy$. Squaring this last inequality and applying both norm equations gives $1786y^2\le1782u^2$, so $1\le y<u$ at a seed. This reasoning needs a checked positive norm-one unit and does not depend on a claim of minimality.

## Complete seed and cycle checks

The continued-fraction columns give 42 adjacent bands $[q,H)$ partitioning $[1,u)$. For adjacent columns $(p,q),(p',q')$ of determinant $\pm1$, write a point as $\alpha(p,q)+\beta(p',q')$ with integer coefficients. Let $B=p^2-1786q^2$ and $C=pp'-1786qq'$. The norm relation implies

$$ |\beta|p\le |B|(H-1)+1782q,\qquad (B\alpha+C\beta)^2=1786\beta^2-1782B. $$

The first inequality follows by taking absolute values in $(py-qx)(py+qx)=By^2+1782q^2$ and using $y\ge q$ and $py+qx\ge py$. This gives a finite coefficient interval in each band. For every coefficient in it, check the two square-root signs in the second identity and recover the other coefficient. The checked bands have nonzero $B$. Filtering by the seed relation gives exactly ten seeds. Both the exact band enumeration and a separate LMM algorithm found the same ten. The certificate proof checks the band coverage and seed completeness directly and does not rely on the LMM output.

The modulo-36 period lengths of the ten seeds are two of length one, four of length two and four of length six. In eight orbits the first coordinate is never $0$ modulo nine. In the other two, the second coordinate is always $1$ modulo four. Checking six iterations from each seed together with the return to the start verifies these statements for all orbit indices. The Lean checker uses the single necessary guard that fails in each orbit. See the ten exact seeds in `proofs/Ordowski224Quotient1786.lean` or print their periods with the replay script.

## Consequences for square-residue counts

When $3^5\parallel n$, write $n=243m$ with $3\nmid m$. Since $A(243)=92$, multiplicativity gives $2\mid A(n)$, and $9\mid n$. This excludes quotient 1786 for all such $n$. For five distinct primes with least prime $3$ and next prime at least $18{,}908$, the earlier reduction forced $3^5\parallel n$ and quotient $1786$. Combining the two proofs moves the unconditional exclusion from $755{,}836$ down to $18{,}908$. The argument permits arbitrary positive exponents and no upper bound on the other primes.

## Three further quotients and the lower cutoff

For any $K>4$, the same descent and checked band inequalities use the equation $x^2-Ky^2=4-K$. These are the precise extensions. Their source and full seed lists are in `proofs/Ordowski224AnchorQuotients.lean`.

| $K$ | Sufficient condition excluding $n^2-1=KA(A-1)$ for positive $n,A$ | Bands | Coefficient values | Seeds | Modulus and period |
| ---: | --- | ---: | ---: | ---: | --- |
| 1543 | $11\mid A$ | 52 | 4,246 | 10 | $22$, period 2 |
| 1750 | $31\mid A$ | 3 | 257 | 2 | $62$, period 15 |
| 1786 | $9\mid n$ and $2\mid A$ | 42 | 3,680 | 10 | $36$, lengths 1, 2, or 6 |
| 1813 | $9\mid n$ | 15 | 1,317 | 4 | $9$, period 1 |

The guards are $y\equiv-1\pmod{22}$, $y\equiv-1\pmod{62}$, the two guards proved above, and $x\equiv0\pmod9$, respectively. At $K=1543$ and $K=1750$, the anchor counts $A(3^3)=11$ and $A(3^4)=31$ supply the guard. At $K=1813$, $a\ge2$ supplies the guard. The four positive-unit pairs, band chains, seeds, and full-period checks are part of the Lean proofs. The independent replay covers 112 bands, 9,500 coefficient values and 26 seeds across the four quotients.

To combine these exclusions, use the earlier window $C_a(1-8/p)<K$ and $K(1-8/p-4/p^2)<C_a$, where $C_a=(16\cdot 3^a/A(3^a))^2$. Since $3\mid n$ forces $K\equiv4\pmod9$, only the indicated integers can survive the strict endpoints at $p\ge9{,}371$.

| $a$ | Strict endpoints | Possible $K$ |
| ---: | --- | ---: |
| 1 | $(571,580)$ | |
| 2 | $(1291,1300)$ | |
| 3 | $(1534,1552)$ | 1543 |
| 4 | $(1741,1750)$ | |
| 5 | $(1777,1795)$ | 1786 |
| 6 | $(1804,1822)$ | 1813 |
| at least 7 | $(1813,1822)$ | |

Both rational and integer cross-product implementations verify the endpoint table. Each remaining quotient is excluded by the corresponding anchor-count or divisibility condition. This lowers the earlier unconditional cutoff of $755{,}836$ to $9{,}371$. Quotient 1750 has an independent exclusion and is not needed at this cutoff.

The orbit restriction acts on exact integer solutions of the norm equation. It is consistent with the earlier theorem that every fixed set of congruences on the original quotient-1786 equation has witnesses. The full conjecture remains open. [Earlier five-prime bound](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0003-v1.0.0) · [Local solubility](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0004-v1.0.0)
