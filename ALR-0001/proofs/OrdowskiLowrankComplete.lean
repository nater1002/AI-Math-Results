import Ordowski224R4Complete
import Ordowski224R3Complete

set_option autoImplicit false
namespace Ordowski224

/-- Exact quotient interface for the independently verified original
finite-set three-prime nondivisibility theorem. -/
theorem rank_three_exact_complete : ExactExclusionAtRank 3 := by
  intro n k _ho hc he
  have hn:1<n := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega))
  apply three_prime_complete hn hc
  refine ⟨k, ?_⟩
  rw [he]
  simp only [Nat.add_sub_cancel]
  ring

/-- Ordowski's congruence for all n>1 with at most four distinct prime
divisors, in the repository's original finite-set count definition.
All prime sizes and all exponent choices are allowed. -/
theorem at_most_four_prime_factors_original (n:ℕ) (hn:1<n)
    (hc:n.primeFactors.card≤4) :
    (n.Prime ∧ n≠2) ↔ residueCount n*(residueCount n-1)∣n^2-1 :=
  at_most_four_prime_factors_original_of_exact_exclusions
    rank_three_exact_complete rank_four_exact_complete n hn hc

#print axioms rank_three_exact_complete
#print axioms at_most_four_prime_factors_original

end Ordowski224

