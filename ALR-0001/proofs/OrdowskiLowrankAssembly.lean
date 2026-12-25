import PattungOmegaTwoSolution

set_option autoImplicit false
namespace Ordowski224

def ExactExclusionAtRank (r:ℕ) : Prop :=
  ∀ (n k:ℕ), Odd n → n.primeFactors.card=r →
    n^2≠k*residueCount n*(residueCount n-1)+1

/-- Composition of the three quotient checks. The assumptions are the
actual original-count exact equation, not auxiliary prime tuple or height
premises. -/
theorem rank_four_exact_exclusion_of_quotient_parts
    (low:∀ n k:ℕ, Odd n → n.primeFactors.card=4 →
      n^2=k*residueCount n*(residueCount n-1)+1 →16<k)
    (mid:∀ n k:ℕ, Odd n → n.primeFactors.card=4 →16<k → k<256 →
      n^2≠k*residueCount n*(residueCount n-1)+1)
    (high:∀ n k:ℕ, Odd n → n.primeFactors.card=4 →
      n^2=k*residueCount n*(residueCount n-1)+1 →k<256) :
    ExactExclusionAtRank 4 := by
  intro n k ho hc he
  exact mid n k ho hc (low n k ho hc he) (high n k ho hc he) he

/-- General total-assembly interface. Its two stated higher-rank proof
parameters must be discharged before any L3 statement for r≤4. Uses the
already verified exact finite-set count rank≤2 theorem. -/
theorem at_most_four_prime_factors_original_of_exact_exclusions
    (h3:ExactExclusionAtRank 3) (h4:ExactExclusionAtRank 4)
    (n:ℕ) (hn:1<n) (hc:n.primeFactors.card≤4) :
    (n.Prime ∧ n≠2) ↔ residueCount n*(residueCount n-1)∣n^2-1 := by
  constructor
  · intro h
    have hl:n.primeFactors.card≤2 := by rw [h.1.primeFactors]; simp
    exact (at_most_two_prime_factors_original n hn hl).mp h
  · intro hd
    by_cases hl:n.primeFactors.card≤2
    · exact (at_most_two_prime_factors_original n hn hl).mpr hd
    have hpw:1≤n^2 := by nlinarith
    have hm : n^2≡1 [MOD OeisA224.a n*(OeisA224.a n-1)] := by
      rw [OeisA224.a_eq_residueCount]
      exact ((Nat.modEq_iff_dvd' hpw).mpr hd).symm
    have ho := ((OeisA224.square_modEq_one_iff_odd_and_dvd n hn).mp hm).1
    obtain ⟨k,hk⟩ := OeisA224.quotient_exists n hn hm
    rw [OeisA224.a_eq_residueCount] at hk
    have he:n^2=k*residueCount n*(residueCount n-1)+1 := by simpa only [mul_assoc] using hk
    rcases (show n.primeFactors.card=3 ∨ n.primeFactors.card=4 by omega) with h|h
    · exact (h3 n k ho h he).elim
    · exact (h4 n k ho h he).elim

#print axioms rank_four_exact_exclusion_of_quotient_parts
#print axioms at_most_four_prime_factors_original_of_exact_exclusions
end Ordowski224
