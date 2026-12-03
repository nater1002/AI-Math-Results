import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- A product of the last three first-power counts gives an exact bound on the next prime. -/
theorem three_first_power_ratio {q r s : ℚ} (hq : 5 ≤ q) (hqr : q < r) (hrs : r < s) :
    1 + 1/q < (1 + 1/q)*(1 + 1/r)*(1 + 1/s) ∧
      (1 + 1/q)*(1 + 1/r)*(1 + 1/s) < 1 + 4/q := by
  have qpos : 0 < q := by linarith
  have rpos : 0 < r := qpos.trans hqr
  have spos : 0 < s := rpos.trans hrs
  have rq := one_div_le_one_div_of_le qpos hqr.le
  have sq := one_div_le_one_div_of_le qpos (hqr.trans hrs).le
  constructor
  · have hr : 1 + 1/q < (1 + 1/q)*(1 + 1/r) := by
      exact lt_mul_of_one_lt_right (by positivity) (by linarith [one_div_pos.mpr rpos])
    exact hr.trans (lt_mul_of_one_lt_right (by positivity) (by linarith [one_div_pos.mpr spos]))
  · have h2 : (1 + 1/q)*(1 + 1/r)*(1 + 1/s) ≤ (1 + 1/q)^3 := by
      rw [pow_succ, pow_two]
      refine mul_le_mul ?_ (by linarith only [sq]) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith only [rq]) (by positivity)
    refine h2.trans_lt ?_
    let x : ℚ := 1/q
    have hx : 0 < x := by dsimp [x]; positivity
    have hx1 : x ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) hq
    have hx2 : x^2 ≤ 1/25 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1/5 + x by positivity)]
    have h3 : 0 < x * (1 - 3*x - x^2) := mul_pos hx (by linarith only [hx1,hx2])
    rw [← mul_one_div 4 q]
    change (1+x)^3 < 1+4*x
    nlinarith only [h3]

#print axioms three_first_power_ratio

end Ordowski224
