# A computer-assisted cutoff at 9,200 in the five-prime branch

Let $A(n)$ count square residues modulo $n$, including zero. If $n=3^a p^b q^c r^d s^e$ with distinct primes $3<p<q<r<s$, all exponents positive, and $p\ge9200$, then $A(n)(A(n)-1)\nmid n^2-1$. The previously proved cutoff $p\ge9371$ is L3. The narrower band $9200\le p<9371$ is proved below using an exact finite check outside Lean. The full cutoff $9200$ is L2.

## Reduce the quotient and exponent pattern

Suppose $n^2-1=K A(A-1)$. The earlier quotient bounds state that $K\equiv4\pmod9$ and

$$ C_a(1-8/p)<K, \qquad K(1-8/p-4/p^2)<C_a, \qquad C_a= (16\cdot3^a/A(3^a))^2. $$

At $p=9200$ the same exact endpoint table as in the earlier proof applies with the last row replaced by $(1813,1831)$. Both functions of $p$ in parentheses increase with $p$. Thus the only additional quotient is $1822$ with $a\ge7$. The exact values of $C_7,C_8$ lie below $1822(1-8/9200-4/9200^2)$, leaving $a\ge9$ for this quotient. The checker verifies these rational comparisons by the closed count and by valuation slices. [Earlier quotient bounds](https://github.com/nater1002/AI-Math-Results/blob/ALR-0006-v1.0.0/ALR-0006/PROOF.md)

For an odd prime $t$ and exponent $f>0$, set $\rho(t,f)=t^f/(2A(t^f))$. Put $Z=\rho(p,b)\rho(q,c)\rho(r,d)\rho(s,e)$, so $(n/A)^2=C_a Z^2$. At exponent one, $\rho(t,1)<1$. At higher exponents, $\rho(t,f)<1+1/t$. If at most three of $b,c,d,e$ are at least two, then $Z^2\le(1+1/p)^6$, giving $(1-6/p)Z^2\le1$ by Bernoulli's inequality. Also $A\ge p^2/4$, and the quotient equation gives $(n/A)^2=K(1-1/A)+1/A^2$. It follows that

$$ K(1-6/p-4/p^2)<C_a\le 16384/9. $$

At $p=9200$ the left side with $K=1822$ is already greater than the right side, so all four exponents are at least two throughout this band.

## Bound the primes

The first three primes after 3 are at least $9200,9202,9204$. At $s\ge9897$, applying $\rho(t,f)<1+1/t$ to the four primes gives an upper bound for $C_a Z^2$ at most $1822(1-4/9200^2)$. This is an exact cross-product check. It contradicts $(n/A)^2>1822(1-1/A)\ge1822(1-4/9200^2)$, so $s<9897$.

For a prime $t\mid n$, the Pell equation in $x=2n,y=2A-1$ implies $(Ky)^2\equiv K(K-4)\pmod t$. For each of the four primes after 3 the right side is a nonzero residue, since $K(K-4)=36\cdot101\cdot911$. Thus only primes in $[9200,9897)$ where $K(K-4)$ is a square can occur. The two implementations identify the same 43 primes by trial division and direct squaring, and by a prime generator and Euler's criterion, respectively. They check ordered quadruples with smallest entry less than 9371. The upper bound using the limiting $C_a$ and the four limiting ratios leaves 6,113 quadruples.

## Cover all exponents by exact intervals

Since each of the four exponents is at least two, $A(t^f)>t^2/3$ and $A>p^8/81$. Hence

$$ 1822(1-81/p^8)<(n/A)^2<1822. $$

Use the following enclosure of $(n/A)^2$ for each exponent family. Keep $a=9,\ldots,31$ exactly and group $a\ge32$ in $[C_{32},16384/9]$. For each prime, handle exponent two and exponent three exactly, and enclose all exponents at least four in $[\rho(t,4),1+1/t]$. These tails are valid because $\rho(t,f)=(1+1/t)/(1+\delta_f/t^{f+1})$ with $\delta_f=t+2$ for even $f$ and $2t+1$ for odd $f$. For either parity $\delta_{f+1}<t\delta_f$, so $\rho(t,f)$ increases. This also proves monotonicity of $C_a$ and its stated limit. Squaring the four local intervals and multiplying with the interval for $C_a$ gives an exact enclosing interval $[L,U]$.

Every exponent is now covered, including all simultaneous infinite tails. A cell is excluded whenever $L\ge1822$ or $U\le1822(1-81/p^8)$. One verifier uses rational products, a preliminary split into $f=2$ and $f\ge3$, and the monotonicity of the anchor interval to test only the first eligible exponent. The second uses integer cross-products, separate prime and residue generation, the valuation-slice count, and directly traverses the final exponent families. They agree on the prime list, the 6,113 tuples, and the empty set of survivors. These checks use exact integer arithmetic and run outside the Lean kernel. Replay with `python3 experiments/ordowski224_quotient1822_upper.py`.
