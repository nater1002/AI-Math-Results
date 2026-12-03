import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- Two prime-power corrections can be bounded by one rational denominator. -/
theorem compound_denominator_bound {c d h j z : ℚ} (hz : 0 < z)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hh : z ≤ h) (hj : z ≤ j)
    (hcd : c*d ≤ z) :
    (1+c/h)*(1+d/j) ≤ 1+(c+d+1)/z := by
  have hp : (1+c/h)*(1+d/j) ≤ (1+c/z)*(1+d/z) :=
    mul_le_mul
      (add_le_add (le_refl 1) (div_le_div_of_nonneg_left hc hz hh))
      (add_le_add (le_refl 1) (div_le_div_of_nonneg_left hd hz hj))
      (by have := hz.trans_le hj; positivity)
      (by positivity)
  refine hp.trans ?_
  rw [← sub_nonpos]
  have heq : (1+c/z)*(1+d/z)-(1+(c+d+1)/z) = (c*d-z)/z^2 := by
    field_simp
    ring
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcd) (sq_nonneg _)

#print axioms compound_denominator_bound

/-- The exact comparison used to reject an entire ordered third-prime interval. -/
theorem ordered_third_prime_window {F H q r : ℚ} (hq : 0 ≤ q) (hH : 0 ≤ H)
    (hqr : q + 2 ≤ r) (hr : H * r^2 < F * (r+1)^2) :
    H * (q+2)^2 < F * (q+3)^2 := by
  have rpos : 0 < r + 1 := by linarith
  have qpos : 0 < q + 3 := by linarith
  have ratio : (q+2)/(q+3) ≤ r/(r+1) := by
    rw [div_le_div_iff₀ qpos rpos]
    nlinarith only [hqr]
  have h1 := pow_le_pow_left₀ (show 0 ≤ (q+2)/(q+3) by positivity) ratio 2
  have h2 := mul_le_mul_of_nonneg_left h1 hH
  have hr' : H * (r / (r+1))^2 < F := by
    rw [div_pow, ← mul_div_assoc]
    exact (div_lt_iff₀ (pow_pos rpos 2)).mpr hr
  have hq' := h2.trans_lt hr'
  rw [div_pow, ← mul_div_assoc] at hq'
  exact (div_lt_iff₀ (pow_pos qpos 2)).mp hq'

/-- The streaming enumerator updates both coefficients of the Pell norm exactly. -/
theorem pell_coefficient_step (p q u v a k : ℤ) :
    (a*p+u)^2-k*(a*q+v)^2 =
      a^2*(p^2-k*q^2)+2*a*(p*u-k*q*v)+(u^2-k*v^2) ∧
    (a*p+u)*p-k*(a*q+v)*q = a*(p^2-k*q^2)+(p*u-k*q*v) := by
  constructor <;> ring

#print axioms ordered_third_prime_window
#print axioms pell_coefficient_step

end Ordowski224
