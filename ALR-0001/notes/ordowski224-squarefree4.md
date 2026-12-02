# Ordowski's congruence for squarefree moduli with four prime factors

**Status, 2026-12-02.** Exhaustive computer-assisted proof for squarefree moduli with exactly four prime divisors. The congruence with four distinct prime divisors and arbitrary exponents remains open. The [three-prime proof](ordowski224.md) supplies the residue-count formulas and the Lean-checked quotient bounds used here.

**Theorem.** For squarefree $n$ with exactly four distinct prime divisors, $A(n)(A(n)-1)\nmid n^2-1$, where $A(n)$ counts the distinct square residues modulo $n$, including zero.

## Cover the primes and the quotient

Even $n$ is excluded by parity. Write odd $n=pqrs$ with $p<q<r<s$, and assume that the quotient $K=(n^2-1)/(A(n)(A(n)-1))$ is integral. Each prime $t$ contributes $t/A(t)=2t/(t+1)$. For an exact prefix with product $m$, count $B=A(m)$, and $j$ assigned primes, the last-prime exponent-one inequality shows that

$$
 K < \left(2^{4-j}\frac mB\right)^2.
$$

Indeed, the upper bound from the three-prime proof for the last prime $s$ is smaller than the limiting square $(2m'/B')^2$, with $m'$ and $B'$ the product and count just before adding $s$, and every unassigned prime preceding $s$ contributes a ratio strictly below two. In particular $K<256$ and, because $2t/(t+1)\ge3/2$, $K>(3/2)^8>4$. Square quotients are excluded by $4n<K-4$, since $n\ge1155$.

For each prefix the generator applies the upper bound, the discriminant filter for its fixed primes, and the necessary condition $\gcd(m,B)=1$. The latter follows because any prime dividing both $m$ and $B$ would divide both $n$ and $A(n)$. If the next unknown prime is at least $L$, the other unknown primes are at least $L+2,L+4,\ldots$. Multiplying the lower ratios from these minima and squaring gives a strict lower bound on the quotient. The generator finds a finite cutoff where this increasing bound eliminates every remaining quotient in the prefix. At the first two stages it enumerates primes below those cutoffs with a sieve whose numeric limit is checked against every cutoff.

For each resulting pair $p,q$ and each possible $K$, the third prime $r$ has another lower bound. Applying the upper bound after assigning $r$ forces

$$
 K B^2(r+1)^2 < 16m^2 r^2,
 \qquad m=pq,\quad B=A(pq).
$$

This is monotone after division by $(r+1)^2$. The generator inverts it by integer bisection to obtain the beginning of a half-open range for $r$. The end comes from the lower quotient bound. The fourth prime remains unbounded at this stage.

## Check each range without bounding the fourth prime

For each cell $(p,q,K,r_{\min},r_{\mathrm{stop}})$, write $T=B(r+1)(s+1)$, so $4A(n)=T$. The necessary equation is

$$
 16((mrs)^2-1)=K T(T-4).
$$

The Lean theorem `two_first_powers_equation` checks this identity. For each small modulus $\ell$ used by the C++ verifier, enumerate the possible residues of $r,s$ and retain each residue of $r$ that has at least one compatible residue of $s$. If $r_{\min}>\ell$, the primes $r,s$ are larger than $\ell$ and cannot have residue zero modulo $\ell$. Adding residue tests to the odd-integer progression preserves every solution of this congruence. The remaining residue tests are applied directly. The search also skips $r\equiv-1\pmod p$ and $r\equiv-1\pmod q$, since either would give a prime divisor common to $A(n)$ and $n$.

For every surviving odd integer $r$, the verifier solves the exact exponent-one quadratic from the three-prime proof using the core $pqr$. Its leading coefficient is positive by the per-cell lower bound on $r$. It uses GMP integers to test the discriminant, root integrality, parity, and $s\ge r+2$. This stage includes possible composite $r$ and $s$ and excludes all ordered odd integer roots in the generated ranges, which includes every possible prime solution.

## Reproduce

In the Cloud laboratory, run `bash scripts/verify_ordowski224.sh`. The public result bundle includes standalone reproduction commands in `VERIFICATION.md`.

The primary run covered 39,239 cells. It established $p<2{,}041$, $q<301{,}317$, and $r<4{,}356{,}721{,}044$ uniformly across all cells. The sieve inspected 346,808,480 residue candidates and checked 7,247,770 quadratics exactly, with zero roots. The cross-check uses different interval bounds, a different set of small moduli, and a direct integer square-root test. It covered 39,277 cells and checked 6,827,365 quadratics, also with zero roots. Arithmetic is exact throughout.
