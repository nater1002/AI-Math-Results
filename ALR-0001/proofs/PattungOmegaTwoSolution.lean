/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Adapted imports for the pinned Lean 4.36 project.
   Source: https://github.com/shaivsaga/oeis-a224-partial-lean/blob/484b17d3f03eda6ae3de139405c69441e69268ae/OmegaTwoSolution.lean -/
import PattungPrimeCases

/-! # Ordowski's conjecture for at most two distinct prime factors -/

namespace OeisA224

/-- This also covers even moduli and positive powers of a single odd prime. -/
theorem conjecture.variants.at_most_two_prime_factors (n : ℕ) (hn : 1 < n)
    (hfactors : n.primeFactors.card ≤ 2) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  rw [square_modEq_one_iff_odd_and_dvd n hn]
  constructor
  · rintro ⟨hp, hne⟩
    have ho := hp.odd_of_ne_two hne
    refine ⟨ho, ?_⟩
    simpa only [pow_one] using (odd_prime_power_dvd_iff n 1 hp ho le_rfl).mpr rfl
  · rintro ⟨ho, hd⟩
    have hn2 : n ≠ 2 := by have := Nat.odd_iff.mp ho; omega
    have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
    rcases (show n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 by omega) with h1 | h2
    · exact ⟨prime_of_single_factor n hn ho h1 hd, hn2⟩
    · exact (no_congruence_of_two_factors n hn ho h2
        ((square_modEq_one_iff_odd_and_dvd n hn).mpr ⟨ho, hd⟩)).elim

end OeisA224

namespace Ordowski224
/-- Original finite-set definition, product divisibility formulation. Full scope
of the externally credited two-prime theorem. -/
theorem at_most_two_prime_factors_original (n:ℕ) (hn:1<n)
    (hfactors:n.primeFactors.card≤2) :
    (n.Prime ∧ n≠2) ↔ residueCount n*(residueCount n-1)∣n^2-1 := by
  have h := OeisA224.conjecture.variants.at_most_two_prime_factors n hn hfactors
  rw [OeisA224.a_eq_residueCount] at h
  have hs:1≤n^2 := by nlinarith
  rw [h]
  exact ⟨fun hc => (Nat.modEq_iff_dvd' hs).mp hc.symm,
    fun hc => ((Nat.modEq_iff_dvd' hs).mpr hc).symm⟩
end Ordowski224
#print axioms OeisA224.conjecture.variants.at_most_two_prime_factors
#print axioms Ordowski224.at_most_two_prime_factors_original
