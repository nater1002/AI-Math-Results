# Prime-power square counts in Ordowski's conjecture

Let $A=A(n)$ be the number of square residues modulo $n$, including zero. If $n>1$ is odd and composite, and either $A$ or $A-1$ is a positive power of a prime, then $A(A-1)$ does not divide $n^2-1$. `Ordowski224.prime_power_counts_excluded` checks the whole statement in Lean with the original finite-set count. There is no bound on the number of distinct prime factors or on the exponents.

## Sign alignment

Write $D$ for the one of $A,A-1$ that is a prime power. If the base is odd, it cannot divide both $n-1$ and $n+1$, so $D$ divides one of them. For base two, write $n=2x+1$. The numbers $x,x+1$ are consecutive, so if $D=2^e$ divides $4x(x+1)$, then $2^{e-1}$ divides one of $2x,2(x+1)$ (also true for $e=1$). Thus $D=du$ and $n=dt+s$ with $s=\pm1$, $u=1$ for odd base and $u=2$ for base two. Here $d,t>0$.

If $D=A$, then $un=At+su$ and reduction of $(un)^2-u^2$ modulo $A-1$ gives $A-1\mid t(t+2su)$. If $D=A-1$, reducing modulo $A$ gives $A\mid t(t-2su)$. Both quantities are positive. In the branch with the minus sign, $n>2A-1$ implies $dt>2du$ and $t>2u$. We also have

$$ t(A-1)\le tD=u(n-s)\le u(n+1). $$

The original count satisfies $A\ge4$ and $n>2A-1$ for odd composite $n$. Indeed, $A$ is multiplicative by the Chinese remainder theorem. For odd primes $p$, the local count is $(p+1)/2$ at exponent one, and for $e\ge2$ it lies strictly below $p^e/2$ and is at least four. For two or more distinct odd factors, the local ratios $p^e/A(p^e)$ are each at least $3/2$, and the local counts each at least two. The Lean proof also shows $p^e/A(p^e)\le3$ for every odd prime power.

## Five or more distinct prime factors

For $p^e\parallel n$ put $f(p,e)=p^{2e}/A(p^e)^3$. At exponent one, $f(p,1)=8p^2/(p+1)^3$, decreasing for $p\ge3$. The exact odd-prime-power count yields $p^e/A(p^e)\le 2(1+1/p)$. For $p\ge5$ and $e\ge2$ this gives

$$ f(p,e)\le \frac{8(1+1/p)^3}{p^2}\le f(p,1), $$

using $(1+1/p)^6\le(6/5)^6<5\le p$. For $p=3$, direct values at $e=1,2$ are $9/8,81/64$, and $e\ge3$ gives $f(3,e)\le512/729<3/4$. Safe upper weights at $3,5,7,11$ are respectively $81/64,15/16,4/5,9/16$. All other weights are at most $1/2$. With at least five primes, the product of local factors is bounded by the product of the four displayed weights and one $1/2$. For a missing displayed prime use the fact that its weight is at least $1/2$, and for any excess primes use $1/2\le1$. The product bounds $n^2/A^3$ by $1/3$.

If $A$ is odd, then $p=3$ can only occur with $e\ge3$ because $A(3)=2$ and $A(9)=4$. The weight at $3$ can become $3/4$. If $3\nmid A$, then $p=5$ can only occur with $e\ge2$ because $A(5)=3$. Its weight can become $9/16$ since $8(6/5)^3/25=1728/3125<9/16$. Either replacement bounds $n^2/A^3$ by $1/6$. Similarly the least possible local counts at $3,5,7,11$ and at the other primes are at least $2,3,4,6,7$, respectively. This gives $A\ge1008$ even when some of the four primes are absent.

Let $Y=(n+1)/(A-1)$. Since $n\ge A\ge1008$, $Y\le(33/32)(n/A)$ and $t\le uY$. For $u=1$ the bound $n^2/A^3\le1/3$ implies $Y^2\le A/2$ and $Y\le A/32$. Hence $t^2+2ut\le 9A/16<A-1$. For $u=2$, the count $D$ is a power of two. If $D=A-1$ then $A$ is odd, and if $D=A$ then $3\nmid A$. Thus $n^2/A^3\le1/6$, giving $Y^2\le A/5$ and $Y\le A/60$. Consequently $t^2+2ut\le 14A/15<A-1$. In both cases a positive integer smaller than $A-1$ would have to be divisible by $A-1$ or $A$, a contradiction.

## At most four distinct prime factors

The local ratio bound gives $n\le81A$ and, as $A\ge4$, $n+1\le109(A-1)$. The alignment inequality gives $1\le t\le218$. For each $t,u,s$ and choice of the prime-power side, check both members of every positive divisor pair of the corresponding positive polynomial $N=t(t\pm2su)$. At least one member of a divisor pair is at most $\sqrt N$, so scanning through $\lfloor\sqrt N\rfloor$ covers all complementary counts. If such a divisor is $A-1$, reconstruct $A$ by adding one. If it is $A$, reconstruct $A-1$ by subtracting one. Recover $n=(D/u)t+s$ and require $u\mid D$, $D$ a prime power, $A\ge4$, $n$ odd, and $2A-1<n\le81A$. Those tests are necessary for every actual counterexample. The verifier rejects a row only if its true square count differs from the proposed one. The closed count used by the checker is proved equal to the original count for every positive odd modulus.

Lean checks the seven half-open parameter ranges $[1,33)$, $[33,65)$, $[65,97)$, $[97,129)$, $[129,161)$, $[161,193)$ and $[193,219)$ by kernel reduction and joins their coverage. An independent replay generates rows twice, from divisor pairs and from direct divisibility tests with all prime powers through $218(218+4)+1=48,397$. Both routes return the same 2,106 distinct candidate $(n,A)$ pairs. A closed formula and a sum by square valuations agree for each candidate; none gives its proposed count. The Python implementations share the row filters and use exact integers. The final theorem depends on neither Python output nor a generated input file.

The result settles the two prime-power branches of the Left to Solve reduction. A remaining odd composite counterexample would have both $A$ and $A-1$ divisible by at least two different primes. The complete Ordowski conjecture remains open. [Root reduction](https://github.com/lefttosolve2/open-math-agents/pull/127915)
