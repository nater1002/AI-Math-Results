import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- For the third or later odd prime, the maximal parity correction still
leaves the normalized repeated-prime ratio above the stated rational scale. -/
theorem third_repeat_normalized_lower {r h c : ℚ} (hr : 7 ≤ r)
    (hh : 0 < h) (hc : 0 ≤ c) (hc_bound : c*r^3 ≤ (r+2)*h) :
    (r+3)/(r+2) < ((r+1)/r)*(h/(h+c)) := by
  have hrp : 0 < r := by linarith
  have h6 : 0 < r-6 := by linarith
  have hscale : 0 < h*(r^3-r*(r+3)*(r+2)/2) := by
    have h_eq : r^3-r*(r+3)*(r+2)/2 = r*(r-6)*(r+1)/2 := by ring
    rw [h_eq]
    positivity
  have hcross : r*(r+3)*c < 2*h := by
    have hm := mul_le_mul_of_nonneg_left hc_bound (show 0 ≤ r*(r+3) by positivity)
    have hsum : r^3*(r*(r+3)*c-2*h) < 0 := by nlinarith only [hm, hscale]
    exact sub_neg.mp (neg_of_mul_neg_right hsum (by positivity))
  have hbound : (r+3)*(r*(h+c)) < ((r+1)*h)*(r+2) := by
    nlinarith only [hcross]
  rw [div_mul_div_comm]
  exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 hbound

/-- One uniform correction bounds the product of three denominator factors. -/
theorem three_tail_denominators {a b c x : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hax : a ≤ x) (hbx : b ≤ x) (hcx : c ≤ x) (hx : x ≤ 1) :
    (1+a)*(1+b)*(1+c) ≤ 1+7*x := by
  have hx0 : 0 ≤ x := ha.trans hax
  have hab : (1+a)*(1+b) ≤ (1+x)*(1+x) := by
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have habc : (1+a)*(1+b)*(1+c) ≤ (1+x)^3 := by
    rw [pow_succ, pow_two]
    exact mul_le_mul hab (by linarith) (by positivity) (by positivity)
  have hx2 : x*x ≤ x := by simpa using mul_le_mul_of_nonneg_left hx hx0
  have hx3 : x*x*x ≤ x*x := by
    have h := mul_le_mul_of_nonneg_right hx (show 0 ≤ x*x by positivity)
    simpa [mul_assoc] using h
  exact habc.trans (by nlinarith only [hx2, hx3])

#print axioms third_repeat_normalized_lower
#print axioms three_tail_denominators

end Ordowski224
