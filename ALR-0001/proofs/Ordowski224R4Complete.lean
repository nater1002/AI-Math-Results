import OrdowskiLowrankAssembly
import OrdowskiExternalR4Below256
import OrdowskiExternalHigh

set_option autoImplicit false
namespace Ordowski224

/-- Full odd rank-four exact exclusion from both actual high and lower
quotient certificates, in the original residueCount definition. -/
theorem rank_four_exact_complete : ExactExclusionAtRank 4 := by
  intro n k ho hc he
  have hlt:k<256 := OrdowskiExternalHigh.high_exclusion n ho hc k
    (by simpa only [OeisA224.a_eq_residueCount] using he)
  exact rank_four_exact_no_k_below_256 ho hc hlt he

/-- Full rank-four nondivisibility, including even n and arbitrary
positive exponents. No bounds, extra prime or count assumptions. -/
theorem four_prime_complete {n:ℕ} (hn:1<n)
    (hc:n.primeFactors.card=4) :
    ¬ residueCount n*(residueCount n-1)∣n^2-1 := by
  intro hd
  have hpw:1≤n^2 := by nlinarith
  have hm:n^2≡1 [MOD OeisA224.a n*(OeisA224.a n-1)] := by
    rw [OeisA224.a_eq_residueCount]
    exact ((Nat.modEq_iff_dvd' hpw).mpr hd).symm
  have ho := ((OeisA224.square_modEq_one_iff_odd_and_dvd n hn).mp hm).1
  obtain ⟨k,hk⟩ := OeisA224.quotient_exists n hn hm
  rw [OeisA224.a_eq_residueCount] at hk
  exact rank_four_exact_complete n k ho hc (by simpa only [mul_assoc] using hk)

#print axioms rank_four_exact_complete
#print axioms four_prime_complete
end Ordowski224

