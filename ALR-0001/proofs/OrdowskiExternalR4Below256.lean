import OrdowskiExternalLow
import OrdowskiExternalMid

set_option autoImplicit false

namespace Ordowski224

/-- All odd four-distinct-prime inputs, with arbitrary positive exponents,
cannot satisfy the original finite-set count equation with quotient below 256.
External certificates: @Mapika PR #13043 and @ECqwq PR #260195, independently
replayed on AI-Math-Lab's pinned Lean/Mathlib. No small-prime hypothesis. -/
theorem rank_four_exact_no_k_below_256 {n k : ℕ} (ho : Odd n)
    (hc : n.primeFactors.card = 4) (hk : k < 256) :
    n^2 ≠ k * residueCount n * (residueCount n - 1) + 1 := by
  intro he
  have he' : n^2 = k * OeisA224.a n * (OeisA224.a n - 1) + 1 := by
    simpa only [OeisA224.a_eq_residueCount] using he
  exact OrdowskiExternalMid.mid_exclusion n k ho hc
    (OrdowskiExternalLow.low_exclusion ho hc he') hk he'

#print axioms rank_four_exact_no_k_below_256

end Ordowski224

