# ALR-0001 | Ordowski's congruence for three and four distinct prime factors

[简体中文](README.zh-CN.md) · Version 1.11.0 · **L2 computer-assisted proof**

Let $A(n)$ count the square residues modulo $n$, including zero. Ordowski asks whether the divisibility $A(n)(A(n)-1)\mid n^2-1$ for $n>1$ characterizes the odd primes. [OEIS A000224](https://oeis.org/A000224)

**Theorem.** The divisibility fails in each of the following cases.

1. $n$ has exactly three distinct prime divisors with arbitrary positive exponents.
2. $n$ has exactly four distinct prime divisors, and at most one of them has exponent greater than one.

3. $n=pqr^e s^f$, where $p<q<r<s$ are prime and the exponents $e,f$ are both at least two.

4. $n=p^e q r^f s$, where $p<q<r<s$ are prime and the exponents $e,f$ are both at least two.

5. $n=pq^e r^f s$, where $p<q<r<s$ are prime and the exponents $e,f$ are both at least two.

6. $n=p^e q^f r s$, where $p<q<r<s$ are prime and the exponents $e,f$ are both at least two.

7. $n=p^e q r s^f$, where $p<q<r<s$ are prime and the exponents $e,f$ are both at least two.

8. $n=pq^e r s^f$, where $p<q<r<s$ are prime and the exponents $e,f$ are both at least two.

9. $n=p^e q^f r^g s$, where $p<q<r<s$ are prime and $e,f,g\ge2$.

10. $n=pq^e r^f s^g$, where $p<q<r<s$ are prime and $e,f,g\ge2$.

11. $n=p^a q r^c s^d$, where $p<q<r<s$ are prime and $a,c,d\ge2$.
12. $n=p^a q^b r s^d$, where $p<q<r<s$ are prime and $a,b,d\ge2$.
13. $n=p^a q^b r^c s^d$, where $p<q<r<s$ are prime and $a,b,c,d\ge2$.

These cases exclude every modulus with exactly three or exactly four distinct prime factors, for all positive exponents. The unrestricted conjecture is open. [Version 1.8.0](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0001-v1.8.0)

## Proof and verification

For a hypothetical odd counterexample, set $K=(n^2-1)/(A(n)(A(n)-1))$, $x=2n$ and $y=2A(n)-1$. The square-count formula and ordered prime bounds give $y<2^{7400}$ when the second or third prime repeats, and $y<2^{6800}$ when the smallest prime repeats. In each domain, two enumerators agreed point by point on the positive solutions of $x^2-Ky^2=4-K$. The interior-position runs checked 558,303 points for 238 nonsquare quotients. The smallest-prime runs checked 834,116 points for 432 nonsquare quotients. Exact factor reconstruction excluded all candidates. The two searches overlap in some Pell points and have different reconstruction rules. [Interior proof](notes/ordowski224-pell.md) · [Smallest-prime proof](notes/ordowski224-smallest-power.md) · [Reproduction and checks](VERIFICATION.md)

For the case where the two largest primes repeat, a bound on the ordered primes and both exponents gives $y<2^{9470}$. The searches over 238 quotients agree on 714,453 positive Pell points. The primary prefix search retained 587 entries. A separate search allows nonminimal divisor pairs and retained 625 entries. In both searches the third-prime and square-count tests exclude every entry. [Two-largest-prime proof](notes/ordowski224-two-largest.md)

For the first and third repeated primes, two exact computations agree on a bound from 34,639 prime-prefix cells. The resulting height is $y<2^{9512}$. Denominator-band enumeration and generalized Pell orbits agree on the count and modular coordinate sums at each of the 432 nonsquare quotients, covering 1,166,702 positive points in each run. Three entries reach the third-prime verification step. None survives. [First-and-third-prime proof and reproduction](notes/ordowski224-first-third-power.md)

For the second and third repeated primes, exact interval inversion yields 15,777 prefix and parity cells and a refined bound $y<2^{8021}$. The two Pell enumeration routes agree on 670,223 positive points across 270 nonsquare quotients. No candidate survives the prefix check. Lean checks the uniform bound on the quotient scale. [Second-and-third-prime proof and reproduction](notes/ordowski224-second-third-power.md)

For the two smallest repeated primes the bound calculation gives $2A(n)-1<2^{10853}$. The two norm-point enumerations agree at each of the 628 nonsquare quotients, covering 1,787,147 positive points in each run. No candidate survives the prefix checks. Lean verifies the joint exponent-tail scale and the ordered factor-sum identities. [Proof and reproduction](notes/ordowski224-first-second-power.md)

For the smallest and largest repeated primes, the ordered quotient windows yield explicit bounds on all four primes. The joint and single-exponent tail bounds give $y<2^{1387}$. The two Pell generators and a separate prime-prefix implementation agree on 170,221 points across all 432 nonsquare quotients, with zero surviving prefixes. [Proof and reproduction](notes/ordowski224-first-last-power.md)

For the second and largest repeated primes, sharper ordered bounds give $y<2^{1191}$. Both Pell generators agree on 89,939 points across 238 nonsquare quotients. A separate Python replay confirms that neither of the two retained prefixes admits a third-prime divisor within its exact bound. [Proof and reproduction](notes/ordowski224-second-last-power.md)

For the three smallest repeated primes, exact bounds on the ordered primes and the three powers give $y<2^{83963}$. Two inversions give the same 48,431 prime-prefix cells over 153 admissible nonsquare quotients. Both Pell enumerators cover 3,018,348 positive points in this domain. No point passes the necessary prefix tests. [Proof and reproduction](notes/ordowski224-first-three-power.md)

For the three largest repeated primes, the ordered windows bound all four bases. The integral quotient gap gives $y<2^{3248}$. Two Pell enumerators and a separate Python prefix check cover 86,886 points over 102 quotients. No point passes the prefix tests. [Proof and reproduction](notes/ordowski224-largest-three-power.md)

For the last three placements, the ordered windows bound the third prime and split its range at an irrational endpoint to bound the largest prime. The resulting heights are $y<2^{4272}$, $y<2^{5033}$ and $y<2^{14881}$. Both Pell generators and the Python replay cover 107,234, 131,099 and 702,632 points, respectively. The 64 prefixes in the first run have no admissible third-prime divisor, and the other two runs retain none. [Proof and reproduction](notes/ordowski224-final-four.md)

Lean verifies square-count multiplicativity, the odd-prime-power formula, the divisibility-to-Pell equivalence, and supporting algebraic inequalities. The denominator-band certificates now cover the full height $1\le y<2^{4272}$ at $K=295,318,337,362$, with 3,112 distinct positive points. They certify the final divisibility exclusion conditional on the prime-prefix bounds. Lean also proves the original congruence fails throughout the boundary family $n=525s$ for prime $s>7$. The complete classification still uses external finite reductions and integer enumeration. [Four kernel-checked quotients](notes/ordowski224-pell-bands.md) · [Lean proofs](proofs)

For odd $n=p^a q r^c s^d$ with $p<q<r<s$ prime and $a,c,d\ge2$, version 1.11.0 gives a full Lean kernel proof that $n^2-1\ne337A(n)(A(n)-1)$. It derives the prime bounds from the original square-count definition, checks six Pell seeds and 90 prime pairs, and excludes every orbit index through modular periods. The 16 third-prime branches are covered in the kernel. This quotient-specific result is L3. The complete classification remains L2. [Proof and replay](notes/ordowski224-pell-modular.md)

## Prior work and authorship

Formal Conjectures PR 8773 treats at most two distinct prime factors and proves finiteness for fixed factor count. The Left to Solve project formalized a partial three-factor overlap with one repeated prime. It also gave a four-prime Pell reduction and height bound, leaving the finite exclusion separate. Priority for the results here remains unconfirmed. The research, code and reports were produced mainly by autonomous AI in Codex. The AI-Math-Lab maintainer organizes and publishes them. Computational cross-checks and AI review were performed. Independent human review and peer review are pending. [Sources and scope](references/ordowski224.md)

## License

The original source code and accompanying documentation included in this result are available under the MIT License to the extent copyright applies. Cited third-party material retains its own terms.

MIT License

Copyright (c) 2026 AI-Math-Lab contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
