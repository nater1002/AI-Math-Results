# ALR-0001 | Ordowski's congruence for at most four distinct prime factors

[简体中文](README.zh-CN.md) · Version 1.12.0 · **L3 (Lean kernel verified)**

Let $A(n)$ be the number of distinct square residues modulo $n$, including zero. Let $\omega(n)$ be the number of distinct prime divisors of $n$.

**Theorem.** For every integer $n>1$ with $\omega(n)\le4$,

$$A(n)(A(n)-1)\mid n^2-1\quad\Longleftrightarrow\quad n\text{ is an odd prime}.$$

All prime sizes and all positive exponents are allowed. In particular, every integer with exactly three or four distinct prime factors fails the divisibility. The unrestricted [Ordowski conjecture (OEIS A000224)](https://oeis.org/A000224), which has no bound on $\omega(n)$, remains open.

## Exact verified statement

[OrdowskiLowrankComplete.lean](proofs/OrdowskiLowrankComplete.lean) proves:

```lean
theorem Ordowski224.at_most_four_prime_factors_original
    (n : ℕ) (hn : 1 < n) (hc : n.primeFactors.card ≤ 4) :
    (n.Prime ∧ n ≠ 2) ↔
      residueCount n * (residueCount n - 1) ∣ n^2 - 1
```

The count `residueCount` is the original finite-set count of [Ordowski224Corner.lean](proofs/Ordowski224Corner.lean), including zero. No bound on the primes or exponent tuple, assumed quotient, assumed height certificate, or additional mathematical hypothesis is present.

## Proof and the change in this version

- Rank at most two: adapt Markus Pattung's complete Lean proof to the original count and local verified prime-power formulas and CRT.
- Rank three: verified squarefree, exactly-one-repeated, and at-least-two-repeated cases, including their actual finite reductions, based on the credited Left to Solve proofs.
- Rank four: derive $K=(n^2-1)/(A(n)(A(n)-1))$ as an integer for a hypothetical odd candidate. The lower quotient argument gives $K>16$. The middle range $17\le K<256$ is eliminated by verified scale bounds, generalized Pell seed coverage, exhaustive bounded orbit checks and a sound square-count screen. The high range proof forces $K<256$, with its finite range and arithmetic tables proved in Lean. The conjunction is impossible. Even integers are handled by the original count parity argument.

Version 1.11.0 already established the complete three- and four-prime classification at **L2** by the project's independent computer-assisted proofs and had a scoped L3 theorem for quotient 337. See the immutable [v1.11.0 release](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0001-v1.11.0). Version 1.12.0 advances the verification level to L3 for the complete rank-at-most-four theorem through an independently checked port and integration of credited existing formal proofs. These external proofs and their mathematical ideas are not claimed as new discoveries by AI-Math-Lab.

All 94 necessary local Lean modules actually compiled in a locked Lean 4.36.0/Mathlib environment, including the final theorem above. Its actual kernel axiom output was `[propext, Classical.choice, Quot.sound]`. No custom axioms, proof holes, or trusted external numerical assertions are relied upon. The reproducible package includes the complete source closure, exact dependency lock and verification script.

[Verification and reproduction](VERIFICATION.md) · [Source credits and licenses](SOURCES.md) · [Kernel receipt](KERNEL_RECEIPT.md).

AI systems assisted the mathematical research, external-proof adaptation, Lean code and verification. The project owner directed and reviewed the work at the project level; independent expert human review and professional peer review have not been obtained. The machine-checked statement is precisely the scoped theorem above.
