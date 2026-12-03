import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- When the repeated prime is smaller, the lower window lies above the prefix scale. -/
theorem reversed_mixed_lower {scale r s k : ℚ} (hscale : 0 < scale) (hr : 0 < r)
    (hrs : r + 2 ≤ s)
    (hlo : (scale * (s / (s + 1)) * (1 + 1 / (r + 2))) ^ 2 < k) : scale ^ 2 < k := by
  have hs : 0 < s := by linarith
  have hprefix : 0 ≤ scale * (s / (s + 1)) := by positivity
  have hrecip := one_div_le_one_div_of_le (show 0 < r + 2 by positivity) hrs
  have hbound : scale ≤ scale * (s / (s + 1)) * (1 + 1 / (r + 2)) := by
    calc
      scale = scale * (s / (s + 1)) * (1 + 1 / s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hprefix
  exact (pow_le_pow_left₀ hscale.le hbound 2).trans_lt hlo

private theorem first_power_ratio_mono {a b offset : ℚ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hoffset : offset ≤ 1) : (a + offset) / (a + 1) ≤ (b + offset) / (b + 1) := by
  have ha1 : 0 < a + 1 := by positivity
  have hb1 : 0 < b + 1 := by linarith
  rw [div_le_div_iff₀ ha1 hb1]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hoffset)]

/-- Two adjacent integer endpoints that lie outside the quotient window exclude every
first-power last base. `offset` may be an upper bound for the reciprocal core count. -/
theorem first_power_endpoint_gap {scale lower upper offset k : ℚ} {s t : ℕ}
    (hlower : 0 < lower) (hls : lower ≤ scale) (hsu : scale ≤ upper)
    (hoffset : 0 ≤ offset) (hoffset1 : offset ≤ 1)
    (hlo : (scale * ((s : ℚ) / (s + 1))) ^ 2 < k)
    (hhi : k < (scale * (((s : ℚ) + offset) / (s + 1))) ^ 2)
    (hnext : k ≤ (lower * (((t : ℚ) + 1) / (t + 2))) ^ 2)
    (hprev : (upper * (((t : ℚ) + offset) / (t + 1))) ^ 2 ≤ k) : False := by
  have hscale : 0 < scale := hlower.trans_le hls
  have hupper : 0 < upper := hscale.trans_le hsu
  rcases le_or_gt s t with hst | hts
  · have hratio := first_power_ratio_mono (show 0 ≤ (s : ℚ) by positivity)
      (show (s : ℚ) ≤ (t : ℚ) by exact_mod_cast hst) hoffset1
    have hle := mul_le_mul hsu hratio (by positivity) hupper.le
    exact (hhi.trans_le ((pow_le_pow_left₀ (by positivity) hle 2).trans hprev)).false
  · have hstep : (t : ℚ) + 1 ≤ (s : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hts
    have hraw := first_power_ratio_mono (show 0 ≤ (t : ℚ) + 1 by positivity)
      hstep (show (0 : ℚ) ≤ 1 by norm_num)
    have hratio : ((t : ℚ) + 1) / (t + 2) ≤ (s : ℚ) / (s + 1) := by
      simpa only [add_zero, add_assoc, one_add_one_eq_two] using hraw
    have hle := mul_le_mul hls hratio (by positivity) hscale.le
    exact ((hnext.trans (pow_le_pow_left₀ (by positivity) hle 2)).trans_lt hlo).false

#print axioms reversed_mixed_lower
#print axioms first_power_endpoint_gap

/-- Completing the square gives a necessary residue condition in every commutative ring. -/
theorem last_base_residue_square {R : Type*} [CommRing R] {m b k s : R}
    (h : (4 * m ^ 2 - k * b ^ 2) * s ^ 2 - 2 * k * b * (b - 1) * s -
      (4 + k * b * (b - 2)) = 0) :
    ((4 * m ^ 2 - k * b ^ 2) * s - k * b * (b - 1)) ^ 2 =
      k * (k - 4) * b ^ 2 + 4 * m ^ 2 * (4 + k * b * (b - 2)) := by
  linear_combination (4 * m ^ 2 - k * b ^ 2) * h

/-- A nonzero last-base residue in the zero-constant branch must solve the remaining factor. -/
theorem last_base_nonzero_factor {F : Type*} [Field F] {a d s : F}
    (hs : s ≠ 0) (h : a * s ^ 2 - 2 * d * s = 0) : a * s = 2 * d := by
  have hfactor : s * (a * s - 2 * d) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hs)

/-- Invert the first-power ratio inequalities to an interval around a single real center. -/
theorem first_power_inverse_window {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x s b : F} (hx : x < 1) (hs : 0 ≤ s) (hb : 0 < b)
    (hlo : s / (s + 1) < x) (hhi : x < (s + 1 / b) / (s + 1)) :
    let center := x / (1 - x)
    (center - (center + 1) / b) < s ∧ s < center := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx
  have hs1 : 0 < s + 1 := by positivity
  have heq : x / (1 - x) - (x / (1 - x) + 1) / b = (x - 1 / b) / (1 - x) := by
    field_simp
    ring
  dsimp only
  rw [heq]
  constructor
  · apply (div_lt_iff₀ hx1).mpr
    nlinarith only [(lt_div_iff₀ hs1).mp hhi]
  · apply (lt_div_iff₀ hx1).mpr
    nlinarith only [(div_lt_iff₀ hs1).mp hlo]

/-- An integral gap of at least one suffices for the lower-tail endpoint test. -/
theorem lower_tail_endpoint_of_margin {f g h c : ℚ}
    (hg : 0 ≤ g) (hc : 0 ≤ c) (hh : c ≤ h)
    (hmargin : g + 1 ≤ f) (hcut : 3 * g * c ≤ h) :
    g * (h + c) ^ 2 ≤ f * h ^ 2 := by
  have hh0 : 0 ≤ h := hc.trans hh
  have hc2 : c ^ 2 ≤ c * h := by nlinarith only [mul_le_mul_of_nonneg_left hh hc]
  have hshift : 2 * c * h + c ^ 2 ≤ 3 * c * h := by linarith only [hc2]
  have h₁ := mul_le_mul_of_nonneg_left hshift hg
  have h₂ := mul_le_mul_of_nonneg_right hcut hh0
  have h₃ := mul_le_mul_of_nonneg_right hmargin (sq_nonneg h)
  nlinarith only [h₁, h₂, h₃]

/-- An integral gap of at least one suffices for the upper-tail endpoint test. -/
theorem upper_tail_endpoint_of_margin {f g h v t : ℚ}
    (hf : 0 ≤ f) (hv : 0 ≤ v) (hh : v ≤ h)
    (hmargin : f * t ^ 2 + 1 ≤ g) (hcut : f * (2 * t + 1) * v ≤ h) :
    f * (t * h + v) ^ 2 ≤ g * h ^ 2 := by
  have hh0 : 0 ≤ h := hv.trans hh
  have hv2 : v ^ 2 ≤ v * h := by nlinarith only [mul_le_mul_of_nonneg_left hh hv]
  have hshift : 2 * t * h * v + v ^ 2 ≤ (2 * t + 1) * v * h := by nlinarith only [hv2]
  have h₁ := mul_le_mul_of_nonneg_left hshift hf
  have h₂ := mul_le_mul_of_nonneg_right hcut hh0
  have h₃ := mul_le_mul_of_nonneg_right hmargin (sq_nonneg h)
  nlinarith only [h₁, h₂, h₃]

#print axioms last_base_residue_square
#print axioms last_base_nonzero_factor
#print axioms first_power_inverse_window
#print axioms lower_tail_endpoint_of_margin
#print axioms upper_tail_endpoint_of_margin

end Ordowski224
