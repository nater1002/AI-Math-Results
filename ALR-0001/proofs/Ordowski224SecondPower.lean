import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Ordowski224

/-- The limiting quotient scale increases within a fixed exponent parity. -/
theorem correction_ratio_mono {u v c : ℚ} (hu : 0 < u) (huv : u ≤ v) (hc : 0 ≤ c) :
    u / (u + c) ≤ v / (v + c) := by
  have hv : 0 < v := hu.trans_le huv
  rw [div_le_div_iff₀ (by positivity : 0 < u + c) (by positivity : 0 < v + c)]
  nlinarith only [mul_le_mul_of_nonneg_right huv hc]

/-- The separation of the last two odd primes strengthens the increasing cutoff. -/
theorem ordered_first_power_tail {r s scale k : ℚ} (hr : 0 ≤ r) (hrs : r + 2 ≤ s)
    (hscale : 0 ≤ scale) (hlo : (scale * (r / (r + 1)) * (s / (s + 1))) ^ 2 < k) :
    (scale * (r / (r + 1)) * ((r + 2) / (r + 3))) ^ 2 < k := by
  have hs : 0 ≤ s := by linarith
  have hfraction : (r + 2) / (r + 3) ≤ s / (s + 1) := by
    rw [div_le_div_iff₀ (by positivity : 0 < r + 3) (by positivity : 0 < s + 1)]
    nlinarith only [hrs]
  have h := mul_le_mul_of_nonneg_left hfraction (show 0 ≤ scale * (r / (r + 1)) by positivity)
  exact (pow_le_pow_left₀ (by positivity) h 2).trans_lt hlo

#print axioms correction_ratio_mono
#print axioms ordered_first_power_tail

end Ordowski224
