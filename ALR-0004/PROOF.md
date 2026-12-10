# Why a finite list of fixed congruences cannot settle quotient 1786

Let $A(n)$ count square residues modulo $n$, including zero, and let
$$F(n,A)=n^2-1-1786A(A-1).$$
For every positive modulus $M$, every bound $L$ and every integer $r\ge3$, there is an odd integer $n$ with exactly $r$ distinct prime factors, $v_3(n)=5$, all its other prime factors greater than $L$, and
$$ F(n,A(n))\equiv0\pmod M. $$
The Lean theorem Ordowski224.quotient1786_local_witness checks this statement, including the use of Dirichlet's theorem. The written construction can put the only other repeated prime at any position after 3 and give it an even exponent. In particular, taking $M$ to be the least common multiple of any finite set of test moduli gives one integer passing all the tests simultaneously.

These are solutions of congruences. They do not establish any exact solution of $F(n,A(n))=0$. In the five-prime case, taking all four new primes above 755,836 gives witnesses in a range where the [exact equation has already been ruled out](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0003-v1.0.0).

## 1. Lift the targets at the two exceptional primes

Write $U=243$ and $C=A(U)=92$. We first find targets $q$ and $B$ such that $F(Uq,CB)\equiv0\pmod M$ and both $q$ and $(q+1)/2$ are units modulo $M$. Work modulo each prime power of $M$.

At powers of 2 take $q=1$, retaining the lift $q\equiv1$ modulo one additional power of 2 so $(q+1)/2$ is odd. At powers of 3 take $q=1$ as well. The two exact identities are
$$
\begin{aligned}
 F(243,92x)/8 &= -1889588 x^2 + 20539x + 7381,\\
 F(243,92(7+27x))/(-243) &= 45350112 x^2 + 23496616x + 3043248.
\end{aligned}
$$
For each respective base $\ell=2,3$, the quadratic coefficient vanishes and the linear coefficient is 1 modulo $\ell$. Starting with any solution modulo $\ell^j$, changing $x$ by a multiple of $\ell^j$ corrects the next digit. Specifically if $f(x)=\ell^j t$, take $x-\ell^j t$. The quadratic formula shows $f(x-\ell^j t)$ is divisible by $\ell^{j+1}$. The base $j=0$ requires no constraint. This proves solvability to every power of 2 and 3.

At every other prime power, take $B=0$ and $Uq\equiv1$ or $-1$. Choose the sign so $q$ is not $-1$ modulo the underlying odd prime. Then $q$ and $(q+1)/2$ are units. The Chinese remainder theorem combines the local targets into an odd class $a$ modulo $2M$ and a class $B$ modulo $M$.

## 2. Realize the targets by actual prime powers

Dirichlet's theorem supplies a prime $q\equiv a\pmod{2M}$ as large as desired. Then $A(q)\equiv(a+1)/2\pmod M$ is a unit. Choose another prime $w\equiv-1\pmod{2M}$. For every $h\ge1$,
$$w^{2h}\equiv1,\qquad A(w^{2h})\equiv1+h\pmod M.$$
The second identity follows from $A(1)=1$ and the exact recurrence
$$A(w^{e+2})-A(w^e)=w^{e+1}(w-1)/2.$$
At even $e$, each term on the right is 1 modulo $M$. Choose $h\ge1$ such that $A(q)(1+h)\equiv B\pmod M$. This works because $A(q)$ is a unit. Then $n=243q w^{2h}$ realizes the two target residues. Each further prime $\equiv1\pmod{2M}$ at exponent one leaves both residues unchanged. Dirichlet permits choosing the primes in increasing order and at any requested lower bound. The only repeated factors are 3 and $w$.

## 3. Two strengthened comparisons

The following are written corollaries.

**Two fixed primes inside the actual second-prime interval.** The same construction works with the first three prime factors fixed at $3^5,18913,18973$, and the last two as large as requested, one at exponent one and one at a higher even exponent. Here
$$U=87197232807,\qquad C=A(U)=8254107428.$$
At powers of 2 use the polynomial $F(U,Cx)/8$. Its quadratic coefficient is even and its linear coefficient is odd because $v_2(C)=2$. At powers of 3 the ratio $C/92$ is a unit, so choose $CB$ congruent to $92(7+27x)$. The same normalized polynomial as above, with constant shifted by $-(U^2-243^2)/243$, still lifts. At the fixed primes 18913 and 18973 take $q=1$ locally. For $F(U,CB)$ the respective roots modulo the prime are $B=16210,15040$. The derivatives there are respectively $4941,9699$ modulo the prime, and hence nonzero. The linear correction lifts each root to every power. For every remaining prime choose $B=0$ and the sign of $Uq\equiv\pm1$ as before.

The exact equation is impossible in this placement. When there is only one repeated prime among the four factors after 3 and it follows some first-power prime, those two normalized ratios multiply to less than one. This uses $u/(u+1)\cdot(1+1/v)<1$ for $u<v$. The other first-power ratios are also less than one. Thus $(n/A(n))^2<C_5$, where $C_5=(16\cdot243/92)^2$. For the least prime after 3 at least 18,908 the bound $A(n)\ge18908^2/4$ suffices to give
$$\frac{C_5}{1-4/18908^2}<1786.$$
This contradicts $K=1786$. For the two fixed primes both placements of the remaining repeated power satisfy the ordering assumption.

**Split-prime condition.** The witnesses in the main theorem can also be chosen so that every prime factor other than 3 splits for the discriminant $K(K-4)=18^2D$, with $D=9823=11\cdot19\cdot47$. To do this, include $4D$ in the test modulus. In step 1 choose the negative sign for the factor supported at 19 and the positive sign at 11 and 47. The negative choice is allowed since $243\not\equiv1\pmod{19}$. The first-power prime $q$ is $1$ modulo 4. By quadratic reciprocity the Jacobi symbol $(243^{-1}/D)=(3/D)=-1$. The sign change at 19 reverses it because $19\equiv3\pmod4$. Thus $(D/q)=1$. The residue $-1$ modulo $4D$ for $w$ and the residue $1$ for the other primes also have character 1. Choose the new primes above $D$ and above the prime divisors of $K$. Each of these primes then admits a root of the quotient equation modulo its own prime-power modulus when the count residue is treated as a free variable. The assertion concerns solvability of these modular equations. It does not assert that the actual $A(n)$ is the root at the variable prime factors.

## Verification and limits

The Lean file proves the main infinite statement using the original A000224 square count. Its only axioms are propext, Classical.choice and Quot.sound. The examples script uses exact modular arithmetic and two distinct formulas for the prime-power count. In its numerical replay it restricts primality tests to SymPy's deterministic 64-bit domain. The theorem itself uses no numerical bound.

The result rules out a proof based solely on failure of the quotient equation modulo a fixed finite collection. It leaves room for inequalities and for congruences at moduli that depend on the actual factorization or the actual square count. The next target is to combine the size bound with such varying divisors, including divisors of $A(n)-1$. The unrestricted conjecture remains open.
