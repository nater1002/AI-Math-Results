# Two interior positions in Ordowski's congruence

Let $A(n)$ count square residues including zero and let $p<q<r<s$ be primes. We exclude $A(n)(A(n)-1)\mid n^2-1$ for $n=pq^e rs$ and $n=pqr^e s$, for every integer $e\ge2$. This argument closes the large second-position interval without testing each prime in it. The earlier direct third-position enumeration gives a separate check. The conjecture with unrestricted factorization remains open.

## A height proved before the Pell search

Even moduli are impossible by parity. For odd moduli write $K=(n^2-1)/(A(n)(A(n)-1))$. The [second-position](ordowski224-second-power.md) and [third-position](ordowski224-third-power.md) reductions give $5\le K\le255$, nonsquare. Both use the strict first-power quotient window at $s$. The repeated prime and its first-power predecessor have product of modulus-to-count ratios less than four. In the second position $p<2047$ and in the third $p<1023$.

Put $f=(8p)^2$, $h=K((p+1)/2)^2$. In both positions a necessary upper bound for $q$ is
$$q\le\left\lfloor\frac{\min(f,h)+\sqrt{fh}}{|f-h|}\right\rfloor.$$
For the second position with $h<f$, the original bound on $s$ also bounds $q$. The single exception $3\cdot5^2\cdot7\cdot s$ is handled directly. Here $(s+1)/2$ divides $525^2-1$ and there are 13 possibilities $s>7$, all failing the original test with $A(n)=88(s+1)/2$. Testing the displayed endpoint for **every odd integer** $3\le p<2047$ and every allowed $K$ gives a maximum of 522,240, strictly below $2^{19}$. The integer division of an integer plus a square root uses the floor of the radical; all denominators are positive and equality with the irrational endpoint is impossible.

**Second position.** Put $F=(8p(q+1))^2<2^{66}$, $H=K(((p+1)/2)q)^2$, $c=q+2$ or $2q+1$. The quotient window requires $H<F$. In either parity take the first $z=q^{e+1}$ above $c(H+\sqrt{FH})/(F-H)<2cF<2^{87}$. The first power of a parity is at most $q^4$ and subsequent powers increase by $q^2$, so this first eligible $z<2^{125}$. The ordered-prime lower window implies $r+1<4Fz^2/(Fz^2-H(z+c)^2)\le4Fz^2<2^{318}$ for the entire parity. This follows from $K>V_e^2(r/(r+1))^4$, monotonicity in the parity, and $(1-1/(r+1))^4\ge1-4/(r+1)$.

Now fix $p,q,r,K$ and let $B=((p+1)/2)((r+1)/2)$, $N=4pr(q+1)<2^{350}$, $D=Bq$, $v=2(q+1)$ and $c_*=2q+1$. The two adjacent-endpoint exclusions in the [third-position proof](ordowski224-third-power.md) apply with repeated base $q$ and first-power prefix $pr$. If $N^2\le KD^2$ the upper window excludes the whole branch. Otherwise the center floor $t<2N^2$ follows from the positive integral denominator $N^2-KD^2$. The two sufficient lower bounds on $q^{e+1}$ are $3KD^2(t+2)^2c_*$ and $N^2(2t+1)v$. Both are below $2^{2125}$ using $t+2\le3N^2$, $2t+1\le5N^2$ and $c_*,v\le2^{20}$. Thus any counterexample has $q^e<2^{2125}$ and core $M=pq^e r<2^{2454}$.

**Third position.** The endpoint $r<(F+\sqrt{FH})/(H-F)$ uses $F=(4pq)^2<2^{62}$ and $H=K(((p+1)/2)((q+1)/2))^2<2^{66}$ with $F<H$. Hence $r<2^{67}$. The adjacent-endpoint argument in the third-position proof gives $e\le25$, so $M=pqr^e<2^{1704}$.

**Last prime.** With $b=A(M)$, put $F=4M^2$, $H=Kb^2$. The first-power window requires $F>H$ and $s<(H+\sqrt{FH})/(F-H)<2F=8M^2$. Therefore $y=2A(n)-1<2n=2Ms<16M^3<2^{7400}$ in both positions. This conservative height does not use the 22,050 or 14,619 computer-generated cells, their local filters, or their accurate prime cutoffs.

## Enumerate all norm points

Set $x=2n$, $y=2A(n)-1$. Expansion gives $x^2-Ky^2=4-K$. The change of variables and a general four-prime reduction by Pell units appear in [Left to Solve PR 121117](https://github.com/lefttosolve2/open-math-agents/pull/121117). That reduction leaves a finite exclusion hypothesis. The search here uses explicit interior-position heights and a unimodular denominator-band enumeration.

Take consecutive columns $(P,Q),(U,V)$ of the usual simple continued fractions for $\sqrt K$, starting with $(\lfloor\sqrt K\rfloor,1),(1,0)$. They have determinant $\pm1$. Use each denominator band $Q\le y\le T=\min(Q_{\rm next}-1,2^{7400}-1)$, skipping empty bands. The recurrence starts at 1, the next denominator is at least the current one, and after the first step every second denominator at least doubles. This partitions all positive denominators. Only the unimodular and coverage properties are needed. Write $(x,y)=a(P,Q)+b(U,V)$. Then $|b|=|Py-Qx|$. Put $D=P^2-KQ^2\ne0$ and $E=PU-KQV$. The identity
$$(Py-Qx)(Py+Qx)=Dy^2+(K-4)Q^2$$
implies $P|b|\le |D|T+(K-4)Q$, using $Py+Qx\ge Py>0$ and $Q\le y\le T$. For each integer $b$ in this closed interval a solution must have
$$(Da+Eb)^2=Kb^2+D(4-K).$$
Test both square-root signs and divisibility by $D$, recover $x,y$, then verify the norm and band. No coprimality of $x,y$ is assumed. The [Lean file](../proofs/Ordowski224Pell.lean) proves all four algebraic steps over the integers. The full executable is outside Lean. Lean proves the boundary case $n=525s$ for all primes $s>7$ from the original square-count definition.

As a separate check, SymPy's LMM algorithm supplies representatives of all norm classes. Use both signs of the first coordinate and positive second coordinate. Multiply by the positive norm-one fundamental unit or its inverse to reach the first strictly positive first coordinate, then advance to the height cutoff. For negative norm and positive second coordinate this procedure stays on the positive-$y$ branch. The resulting **sets of ordered pairs** agree exactly for each $K$, including boundary bands. Direct enumeration through $y=2048$ checks all quotients as a small positive control.

## Recover the prescribed factorization

Retain $x\equiv2\pmod4$, odd $y$ and the necessary minimal $n\ge3\cdot5^2\cdot7\cdot11$. Recover $p$, then $q$, as the least prime divisors of $n$ and $n/p$ within their proved bounds, and reject $p^2\mid n$. A prime-product tree skips a block only when its gcd with the argument is one or the entire block exceeds the cap. A second-position candidate requires $q^2\mid n$; a third-position candidate requires the opposite.

* For the second position remove the full power $q^e$ and set $T=n/(pq^e)$, $C=A(p)A(q^e)$. Then $rs=T$ and $r+s=4A(n)/C-T-1$. Test integer divisibility, perfect-square discriminant, parity and $q<r<s$. The alternate terminal test sums the square-unit counts and bisects $r+T/r$ on the positive integers up to $\lfloor\sqrt T\rfloor$.
* For the third position put $T=n/(pq)$ and $C=A(p)A(q)$. For each $2\le e\le25$ a solution satisfies $4A(n)/C=(T+r^e)Z_e(r)$ where $Z_e(r)=(r+c/r^e)/(r+1)$, with $c=r+2$ or $2r+1$. This function on the right is strictly increasing for $r\ge7$. Indeed the derivative of $Z_e$ has the sign of $r^{e+1}+r(c'(r+1)-c)-ec(r+1)$. Here $c'(r+1)-c=\pm1$, and $r+e(2r+1)(r+1)<(3e+1)r^2\le r^{e+1}$ since $r^{e-1}\ge3e+1$ by induction from $e=2$. Exact integer bisection therefore tests all candidates. Its upper endpoint covers the lesser of the quotient bound and $T^{1/(e+1)}$. Test divisibility by $r^e$ and ordering at equality. An integer solution would be reported even without certifying primality of the last two recovered factors.

## Full-range receipt

The [eight contiguous quotient shards](../checkpoints/ordowski224-pell/full-range.tsv) cover 238 nonsquares. At the proved height both enumerators produced 558,303 positive Pell points, counted across quotients. After prefix tests 629 second-position pairs and 3,277 third-position pairs remained. No reconstruction succeeded. The exceptional 13 final-base tests are separate. The independent direct third-position search and the low-range direct second-position run are additional evidence. A relaxed Pell search considered 750 second-position and 4,884 third-position prefixes using all bounded divisor pairs. A separate terminal modular test checked for potential third-position solutions. No relaxed prefix remained unresolved. Reproduce from the project root with Python 3.12 and SymPy 1.14.

```bash
python3 experiments/ordowski224_pell.py --self-check
python3 experiments/ordowski224_pell.py --cross-check --check-endpoints --bits 7400
python3 experiments/ordowski224_pell_independent.py
```

Use `--first-k START --stop-k STOP` for any recorded half-open shard. No point list, VM state, or floating-point computation is required.
