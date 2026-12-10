# Monotone prime windows for quotient 1822

Suppose $n=3^a p^b q^c r^d s^e$ with $3<p<q<r<s$ prime and all exponents positive. If $p\ge6918$, then $A(n)(A(n)-1)\nmid n^2-1$. This is an L2 extension of the cutoff 9200. The previous cutoff 9371 remains L3. The new finite checks cover all exponents through explicit infinite tails.

## Reduce the band

In the only new band $6918\le p<9200$, the exact quotient window already leaves $K=1822$ and $a\ge9$. Write $K=(n^2-1)/(A(A-1))$ and use

$$ \frac{(n/A)^2}{K}=1-\frac1A+\frac1{K A^2},\qquad
\frac{(n/A)^2}{K}=\frac{C_a}{K}\prod_{t\in\{p,q,r,s\}}\rho(t,f_t)^2. $$

Here $C_a=(16\cdot 3^a/A(3^a))^2<16384/9$ and $\rho(t,f)=t^f/(2A(t^f))$. The necessary square condition $K(K-4)\equiv(K(2A-1))^2\pmod t$ restricts $t\ge6918$ to primes modulo which $36\cdot101\cdot911$ is a nonzero square. The first three such primes are $6983,7019,7127$. The two prime generators independently check this list along with all admissible primes through the last-prime bound.

For any first-power factor $\rho(t,1)<1$. If at most three factors are repeated, the product is at most the product of $(1+1/t)^2$ at the three smallest admissible primes, since all the local ratios are bounded above by $1+1/t$. This gives an upper bound $V$ on $(n/A)^2/K$. Exact cross multiplication gives $V\le 1-4/6983^2$. Since $A\ge p^2/4$, the strict lower bound from the quotient identity contradicts this. All four exponents are at least two. If $s\ge938059$, include the fourth upper factor $(1+1/938059)^2$ in the same calculation. The resulting upper bound is still at most $1-4/6983^2$. Thus $s<938059$.

## Windows and all exponent tails

Let $S=2^{60}$. The count satisfies $A>p^8/81>S$ since $A(t^f)>t^2/3$ for the four repeated factors. Thus the normalized product is strictly between $(S-1)/S$ and $1$. Use integer outward rounding at this single scale. Round each lower endpoint down and each upper endpoint up. If two rounded endpoints are $l_1,l_2$ or $u_1,u_2$, multiply them and return $\lfloor l_1l_2/S\rfloor$ or $\lceil u_1u_2/S\rceil$. Each rounded local endpoint is at most $11S/10$ and the normalized anchor endpoint is at most $S$. A rounded multiplication therefore increases the upper bound by a factor at most $11/10$ and adds at most one. Through four products the endpoint is bounded by $(11/10)^4S+7<2S$. Products and the ceiling adjustment fit below $2^{128}$.

Use exact $a=9,\ldots,39$ and the enclosure $[C_{40},16384/9]$ for $a\ge40$. At each of $p,q,r,s$ cover $f=2,3,4$ exactly and use $[\rho(t,5),1+1/t]$ for $f\ge5$. The odd-prime-power square-count formula makes these tails monotone. Initially use the wider $[\rho(t,2),1+1/t]$ to find candidate cells. Both bounds decrease with $t\ge5$. For the lower bound, $\rho(t,2)=t^2/(t^2-t+2)$ and cross multiplication for $5\le t\le u$ gives $(u-t)(tu-2(t+u))\ge0$. [9,200 proof](https://github.com/nater1002/AI-Math-Results/blob/ALR-0006-v1.1.0/ALR-0006/PROOF-9200.md)

For the prefix search, fix $p,q,r$ and one anchor interval. As $s$ increases, the lower and upper product endpoints are nonincreasing. The possible values of $s$ form the intersection of the suffix with lower endpoint less than $S$ and the prefix with upper endpoint greater than $S-1$. Both ends are found by binary search in the sorted list of admissible primes. A direct exponent refinement checks every remaining cell. The second search enumerates the possible prime quadruples and narrows the *anchor* interval in the opposite direction, using monotonicity in $a$. It uses the valuation-slice formula instead of the closed formula to construct the same rational counts, then checks exponent pairs for the first and last two primes independently. Both start with an asymptotic upper bound on the ordered prefixes. If this bound fails at the smallest possible next primes, all larger choices fail as well.

The algorithms agree on 36,680 globally admissible primes, 1,156,215 prime triples after the asymptotic bound, 20,602,845 coarse prime-and-anchor cells, and zero surviving exponent cells. The finite checks run outside Lean. Their five contiguous ranges for $p$ are stored as compact receipts. No large candidate data are required.

~~~bash
g++ -std=c++20 -O3 -Wall -Wextra -Werror experiments/ordowski224_quotient1822_windows.cpp -lgmpxx -lgmp -o /tmp/ordowski1822-windows
for route in prefix tuple; do
  /tmp/ordowski1822-windows 6918 9200 "$route"
done
~~~
