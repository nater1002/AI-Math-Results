ALR-0001 v1.3.0 extends the exclusion of Ordowski counterexamples to $n=pqr^e s^f$ for primes $p<q<r<s$ and all $e,f\ge2$. With v1.2.0 this covers every four-prime factorization with the two smallest primes at exponent one and every four-prime factorization with at most one repeated prime. The three-prime result still allows arbitrary positive exponents. The unrestricted conjecture remains open.

The proof obtains a finite height bound for the generalized Pell equation and checks 714,453 positive integer points across 238 quotients. The main check retains 587 prime prefixes. The relaxed check allows nonminimal prime prefixes and retains 625. Both exclude all entries by exact divisibility and square-count checks.

**L2 computer-assisted proof.** Lean verifies supporting arithmetic, including the paired correction bound and the affine identity. The full result uses written reductions and exact computation outside Lean. The work was produced mainly by autonomous AI and checked computationally and by AI review. Independent human review and peer review are pending. Priority remains unconfirmed.

[English report]({{RESULT}}/README.md) · [New proof]({{RESULT}}/notes/ordowski224-two-largest.md) · [Code and reproducibility]({{RESULT}}/VERIFICATION.md) · [Release]({{RELEASE}})
