# ANR-0001 — Negative results and exact controls for Ordowski's conjecture

[English](README.md) · [简体中文](README.zh-CN.md)

**Version 1.0.0 · 2026-12-30 · L1 (reproducible finite evidence), not a theorem release.** This note records five failed implications and their exact witnesses. It neither proves nor disproves the unrestricted conjecture. No Lean verification or independent external peer review is claimed.

Let $A(n)$ be the number of distinct squares modulo $n$, including zero, and put $B(n)=A(n)-1$. Ordowski's conjecture asks whether, for $n>1$, $A(n)B(n)\mid n^2-1$ is equivalent to $n$ being an odd prime. Write $D_A=\gcd(A(n),n^2-1)$, $D_B=\gcd(B(n),n^2-1)$ and $D=\gcd(A(n)B(n),n^2-1)$. A count is fully paid only when its corresponding gcd equals the count. CRT gives $A(\prod p_i^{e_i})=\prod A(p_i^{e_i})$. All examples are actual integer inputs with known prime-power decomposition, not free Pell variables or conjecture counterexamples.

## 1. Deletion does not preserve payment of the predecessor count

Take $N=7\cdot11\cdot23\cdot47\cdot283=23,556,071$. Its true count is $981,504$; $D_B=B=981,503$, but $D_A=48$. Deleting the prime 7 gives $N'=3,365,153$, $A(N')=245,376$, and $\gcd(A(N')-1,N'^2-1)=13$, not $245,375$. Deleting any of the other four primes gives gcd 1 (see the verifier).

Thus full predecessor payment alone does not imply full predecessor payment after deleting a genuine CRT row. This witness does **not** have full payment of both counts and does not refute a descent statement requiring the full original conjectural equality.

## 2. Equal-count permutations do not transfer full payment

For a fixed squarefree cofactor $m$ and three rows with $x_i=u_iv_i$, define $p_{i,\pi}=2u_iv_{\pi(i)}-1$. Whenever the resulting primes are distinct and coprime to $m$, the six inputs $N_\pi=m\prod_i p_{i,\pi}$ have identical actual count $A(m)\prod_i u_iv_i$.

- Set $m=7\cdot283$, $u=(2,12,3)$, $v=(3,1,8)$. All six valid inputs have $A=981,504$. Only $23,556,071$ fully pays $B$; all five alternatives have $D_B=1$.
- Set $m=29\cdot107$, $u=(3,1,10)$, $v=(7,22,3)$. All six have $A=11,226,600$. Only $322,764,751$ fully pays $A$; the five other $D_A$ values are $504,120,168,264,168$.

The matrix $[2u_iv_j-1]$ has rank at most two, so the signed product sum in its three-by-three determinant vanishes. The genuine equal-count inputs can satisfy an exact determinant identity without transferring the desired divisibility. Neither control establishes anything about descent from an input with full joint payment.

## 3. Tensorizing the exact count need not force additional returning channels

For each real row $d_i=p_i^{e_i}$, $x_i=A(d_i)$, form the symmetric two-by-two matrix with diagonal $x_i$ and off-diagonal $d_i-x_i$. Its sum/difference vectors diagonalize it over any odd modulus, with eigenvalues $d_i$ and $2x_i-d_i$. The tensor matrix consequently has eigenvalues

$$
\lambda_S=\prod_{i\notin S}d_i\prod_{i\in S}(2x_i-d_i).
$$

For the first grid's seed $23,556,071$, $B=743\cdot1321$. On either prime layer, among the 32 channels only the empty and full subsets satisfy $\lambda_S^2=1$ modulo the layer; the other 30 do not. For the non-squarefree seed $2295=3^3\cdot5\cdot17$, $A=297$, $B=296$ and $D_B=B$; modulo 37 only the empty subset returns.

This refutes the implication from full $B$-payment to an additional nontrivial returning channel in this particular tensor construction. It does not exclude every possible arithmetic tensor method.

## 4. Layer coverage across different inputs cannot be merged

The following six squarefree inputs each have at least five distinct prime factors, the same true $A=11,642,400$, and are coprime to $M=A(A-1)=135,545,466,117,600$.

| Known prime bases | $D=\gcd(M,N^2-1)$ |
|---|---:|
|13, 19, 23, 29, 43, 83|1320|
|13, 19, 23, 41, 1319|2400|
|13, 23, 43, 59, 419|329616|
|13, 23, 43, 71, 349|74664|
|13, 29, 31, 139, 197|49440|
|29, 43, 47, 59, 97|3528|

Their least common multiple is exactly $M$, yet no individual $D=M$. Thus a universal claim that every such fixed-count family shares one unpaid prime-power layer is false under just these hypotheses. Collective coverage from different integers does not supply a single exact solution.

## 5. Even an exhaustive fixed-count one-/two-point calibration can miss nonpayment

Let $N=47\cdot73\cdot109\cdot137\cdot277=14,192,129,071$. Then $A=468,424,440$, $B=7q$ where $q=66,917,777$ is prime. All $A$ and exactly 7 of $B$ divide $N^2-1$; the remainder modulo $q$ is 40,513,091. Thus $N$ is not a conjecture counterexample.

If $N^2\equiv1\pmod M$, where $M=A(A-1)$, each of the following identities is necessary:

$$
\gcd(M,L^2-1)=\gcd(M,L^2-N^2),
$$
$$
\gcd(M,U^2-V^2)=\gcd(M,U^2-N^2V^2).
$$

The tests here use alternative actual inputs with the same $A$, excluding the seed and (for ordered pairs) identical endpoints. This restriction is essential: allowing arbitrary endpoints can simply retest $N^2-1$.

The complete fixed-count inverse set contains 2,075 positive integers (686 odd, 1,389 even). Every one of the 2,074 alternatives passes the first identity, and all 4,299,402 ordered pairs of distinct alternatives pass the second. The exact certificate avoids computing all pairs: put $z=N^2\bmod q$, and let $S$ be the set of alternative squares modulo $q$. The verifier checks that all 2,074 values are distinct and nonzero, $1,z\notin S$, and $S\cap zS=\varnothing$. Outside $q$, the seed already satisfies the equation modulo every layer of $M/q$. These facts imply both full-modulus gcd identities. They do not show that higher-point tests cannot work.

### Completeness of the fixed-count inverse census

For odd $p$, the local formula is

$$
A(p^e)=\frac{p^{e+1}+c_e}{2(p+1)},\qquad
c_e=\begin{cases}p+2&e\text{ even},\\2p+1&e\text{ odd}.\end{cases}
$$

Separate zero and the even valuations $2j<e$; the unit squares modulo $p^{e-2j}$ number $(p-1)p^{e-2j-1}/2$. For $p=2$, zero contributes one, and the unit-square count modulo $2^t$ is 1 for $t=1,2$ and $2^{t-3}$ for $t\ge3$; sum over $t=e,e-2,\ldots>0$. These counts give $A(p^e)\ge p^e/3$ for odd prime powers and $A(2^e)\ge 2^e/8$. For any fixed target $a>1$, each possible local count $x>1$ divides $a$. Simple odd rows are determined by $p=2x-1$; repeated odd rows satisfy $p^e\le3a$, and even rows satisfy $2^e\le8a$. Listing these finite rows and recursively dividing $a$, using strictly increasing prime bases, includes every CRT decomposition once. It covers all positive input integers of this fixed count, not only squarefree or odd inputs.

## Verification, references and scope

Run node verify.js (Node.js 18+; no external packages). See the [exact output](exact-output.txt). The small prime-power counts in sections 1–4 are evaluated directly from literal residue sets; the inverse census in section 5 uses the mathematically bounded loops above and exact BigInt arithmetic. The report and code were prepared with AI assistance; a separately written finite verifier was executed during publication. No external peer review, human mathematical certification, Lean kernel verification, or priority claim is made. The conjecture remains open; the published low-rank classification is recorded separately in [ALR-0001](../ALR-0001/README.md).

- [OEIS A000224](https://oeis.org/A000224), original conjecture attributed to Thomas Ordowski; statement and local counting formulas, accessed 2026-12-30.
- Steven R. Finch and Pascal Sebah, [Squares and Cubes Modulo n](https://arxiv.org/abs/math/0604465).
- [Square residues and Ordowski's congruence — partial Lean work](https://github.com/shaivsaga/oeis-a224-partial-lean), related work listed by OEIS.
- [Agentic Conjectures, A000224 details](https://github.com/umaia1234/agentic-conjectures/blob/main/problems/oeis-a000224/DETAILS.md), related partial research.

No new theorem of unrestricted composite exclusion is asserted; failure of the stated implications does not prove that stronger hypotheses or different methods fail.
