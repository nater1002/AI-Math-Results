import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- A common power cutoff gives a strict rational lower scale for the two-exponent tail. -/
theorem joint_tail_scale {F H C Z : ℚ} (hH : 0 < H) (hFH : H < F)
    (hC : 0 < C) (hCZ : C ≤ Z) (hZ : 4*C*F ≤ (F-H)*Z) :
    H*(Z+C)^2 < F*Z^2 := by
  have hF : 0 < F := hH.trans hFH
  have hZp : 0 < Z := hC.trans_le hCZ
  have hc2 : C^2 ≤ C*Z := by
    nlinarith only [mul_le_mul_of_nonneg_left hCZ hC.le]
  have hcorr : 2*C*Z+C^2 ≤ 3*C*Z := by linarith only [hc2]
  have hleft := mul_le_mul_of_nonneg_left hcorr hH.le
  have hmid := mul_lt_mul_of_pos_right hFH (show 0 < 3*C*Z by positivity)
  have hlast := mul_le_mul_of_nonneg_right hZ hZp.le
  have hextra : 0 < C*F*Z := by positivity
  nlinarith only [hleft, hmid, hlast, hextra]

/-- Once the product of two positive ordered factors is fixed, their sum is
nonincreasing as the smaller factor advances toward its square root. -/
theorem complementary_factor_sum {P r u : ℚ} (hr : 0 < r) (hru : r ≤ u)
    (hu : u^2 ≤ P) : u + P/u ≤ r + P/r := by
  have hup : 0 < u := hr.trans_le hru
  have hruP : r*u ≤ P := by
    have h := mul_le_mul_of_nonneg_right hru hup.le
    rw [← pow_two] at h
    exact h.trans hu
  have hid : (r+P/r)-(u+P/u) = (u-r)*(P-r*u)/(r*u) := by
    field_simp
    ring
  rw [← sub_nonneg, hid]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hru) (sub_nonneg.mpr hruP)) (by positivity)

/-- The inverse square-count test for two first-power factors. -/
theorem last_two_product_sum {r s B : ℤ} (hB : B = (r+1)*(s+1)) :
    (B-r*s-1)^2 - 4*(r*s) = (s-r)^2 := by
  rw [hB]
  ring

#print axioms joint_tail_scale
#print axioms complementary_factor_sum
#print axioms last_two_product_sum

end Ordowski224
