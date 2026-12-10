# A smallest-prime bound for arbitrary factor count

For an odd counterexample to Ordowski's congruence with $r\ge2$ distinct prime divisors, the smallest prime divisor $p$ satisfies
$$p<2r(4^r+1).$$
This gives $p<10250$ for five distinct primes. The proof covers arbitrary exponents and all $r\ge2$. It sharpens the smallest-prime obstruction $p<16\cdot8^r$ reported in [Left to Solve PR #1064](https://github.com/lefttosolve2/open-math-agents/pull/1064). The [general finite height bound](https://github.com/lefttosolve2/open-math-agents/pull/9720) places a separate restriction on the entire modulus.

Write $B=4^r$, and let $K=(n^2-1)/(A(A-1))$ with $A=A(n)$. For a prime power $t^e$ with $t$ odd,
$$2\left(1-\frac1{t+1}\right)\le\frac{t^e}{A(t^e)}
\le\frac{2}{1-1/(t+1)}.$$
These inequalities follow from the [prime-power count](https://github.com/nater1002/AI-Math-Results/blob/ALR-0001-v1.11.0/ALR-0001/notes/ordowski224.md). Also $A(t^e)\ge A(t)=(t+1)/2$ by reducing residues modulo $t$. Since $r\ge2$, $A\ge (p+1)^2/4$ by multiplicativity. Write $w=p+1$ and assume $p\ge 2r(B+1)$. The quotient identity and $A\le n$ give
$$
K>\frac{n^2}{A^2}\ge B(1-1/w)^{2r}\ge B(1-2r/w)>B-1.
$$
The other side uses $1-1/A\ge1-4/w^2$ and Bernoulli's inequality:
$$
K<\frac{B}{(1-1/w)^{2r}(1-4/w^2)}
\le\frac{B}{(1-2r/w)(1-4/w^2)}
\le\frac{B}{1-2r/w-4/w^2}\le B+1.
$$
For the last inequality, $w\ge2r(B+1)+1$ implies
$w(w-2r(B+1))\ge w\ge4(B+1)$, which is equivalent to $2r/w+4/w^2\le 1/(B+1)$. The denominators are positive. Therefore $K=B$ must be a square.

To exclude any square quotient in this situation, observe that $A^2\ge n$. For each prime first power this follows from $(t+1)^2\ge4t$. At exponent $e\ge2$, the unit squares alone number $(t-1)t^{e-1}/2\ge t^{e/2}$. Then $K<2n$ because $A-1\ge A/2$. If $K=m^2>4$, put $x=2n$ and $y=2A-1$. The factored norm gives $(my-x)(my+x)=m^2-4>0$. The first factor is a positive integer, so $K-4\ge my+x>4n$, a contradiction.

This is an infinite-range exclusion under a lower bound on the smallest prime. The remaining small-prime branches for $r\ge5$ have not been exhausted. An exact reciprocal-sum variant follows by replacing $2r/w$ with $2\sum_{t\mid n,\ t\ {\rm prime}}1/(t+1)$ using the product inequality $\prod_i(1-a_i)\ge 1-\sum_i a_i$. If that sum plus $1/A$ is at most $1/(4^r+1)$, the same two-sided argument excludes the modulus. The [Lean lemma](proofs/Ordowski224Rough.lean) verifies that the rational density bounds force $B-1<K<B+1$ under the stated smallest-prime threshold. The assembly with the square counts, the product bounds and the nonsquare-quotient argument is still a written proof.
