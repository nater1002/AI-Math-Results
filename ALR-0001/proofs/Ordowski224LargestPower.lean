import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- Compose the last prime's higher-power window with the preceding first power.
`scale` is four times the modulus-to-square-count ratio of the fixed prefix. -/
theorem mixed_pair_bounds {scale r s k : ℚ} (hscale : 0 < scale) (hr : 0 < r)
    (hrs : r + 2 ≤ s)
    (hlo : (scale * (r / (r + 1)) * (1 + 1 / (s + 2))) ^ 2 < k)
    (hhi : k < (scale * (r / (r + 1)) * (1 + 1 / (s - 2))) ^ 2) :
    (scale * (r / (r + 1))) ^ 2 < k ∧ k < scale ^ 2 := by
  have hs2 : 0 < s - 2 := by linarith
  have hsplus : 0 < s + 2 := by linarith
  have hprefix : 0 ≤ scale * (r / (r + 1)) := by positivity
  have hright : scale * (r / (r + 1)) * (1 + 1 / r) = scale := by field_simp
  have hupper : scale * (r / (r + 1)) * (1 + 1 / (s - 2)) ≤ scale := by
    calc
      _ ≤ scale * (r / (r + 1)) * (1 + 1 / r) := by
        apply mul_le_mul_of_nonneg_left _ hprefix
        have h := one_div_le_one_div_of_le hr (show r ≤ s - 2 by linarith)
        linarith
      _ = scale := hright
  constructor
  · refine (pow_le_pow_left₀ hprefix ?_ 2).trans_lt hlo
    have hnonneg : 0 ≤ 1 / (s + 2) := by positivity
    have hfactor : 1 ≤ 1 + 1 / (s + 2) := by linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfactor hprefix
  · have hnonneg : 0 ≤ scale * (r / (r + 1)) * (1 + 1 / (s - 2)) := by positivity
    exact hhi.trans_le (pow_le_pow_left₀ hnonneg hupper 2)

/-- A first power followed by a larger prime power contributes a product of ratios below four. -/
theorem neighboring_power_ratio {r s ratio : ℚ} (hr : 0 < r) (hrs : r < s)
    (hbound : ratio ≤ 2 * (s + 1) / s) : 2 * r / (r + 1) * ratio < 4 := by
  have hs : 0 < s := hr.trans hrs
  have hinv : 1 / s < 1 / r := one_div_lt_one_div_of_lt hr hrs
  have hlt : ratio < 2 * (1 + 1 / r) := by
    calc
      ratio ≤ 2 * (s + 1) / s := hbound
      _ = 2 * (1 + 1 / s) := by field_simp
      _ < 2 * (1 + 1 / r) := by linarith
  calc
    _ < 2 * r / (r + 1) * (2 * (1 + 1 / r)) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = 4 := by
      field_simp
      ring

/-- The generator's Bernoulli cutoff excludes the entire tail of first powers. -/
theorem bernoulli_prime_cutoff {p k d b : ℚ} {t : ℕ}
    (hp : 0 < p) (hd : 0 ≤ d)
    (hcut : 2 * (t : ℚ) * d ≤ (d - k * b ^ 2) * (p + 1)) :
    k * b ^ 2 ≤ d * (p / (p + 1)) ^ (2 * t) := by
  have hp1 : 0 < p + 1 := by positivity
  have hratio : 0 ≤ p / (p + 1) := by positivity
  have hb := one_add_mul_sub_le_pow (show -1 ≤ p / (p + 1) by linarith) (2 * t)
  have heq : p / (p + 1) - 1 = -(1 / (p + 1)) := by
    field_simp
    ring
  rw [heq, Nat.cast_mul, Nat.cast_ofNat] at hb
  have hscaled : 2 * (t : ℚ) * d / (p + 1) ≤ d - k * b ^ 2 :=
    (div_le_iff₀ hp1).mpr hcut
  have hrearrange : k * b ^ 2 ≤ d * (1 + 2 * (t : ℚ) * -(1 / (p + 1))) := by
    linarith only [hscaled, show d * (1 + 2 * (t : ℚ) * -(1 / (p + 1))) =
        d - 2 * (t : ℚ) * d / (p + 1) by ring]
  exact hrearrange.trans (mul_le_mul_of_nonneg_left hb hd)

/-- Remove the variable part of the correction term from the affine obstruction modulo `s`. -/
theorem affine_constant_at_zero {s b k slope intercept : ℤ}
    (h : s ∣ (2 * (s + 1)) ^ 2 +
      k * (b * (slope * s + intercept)) * (b * (slope * s + intercept) - 2 * (s + 1))) :
    s ∣ 4 + k * (b * intercept) * (b * intercept - 2) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w - (4 * s + 8 + k *
    (b * slope * (b * intercept - 2) + b * intercept * (b * slope - 2) +
      b * slope * (b * slope - 2) * s)), ?_⟩
  linear_combination hw

/-- Cancel the factor four in the residue test for the even exponent when `s` is odd. -/
theorem affine_even_residue {s b k : ℤ} (hs : Odd s)
    (h : s ∣ (2 * (s + 1)) ^ 2 + k * (b * (s + 2)) * (b * (s + 2) - 2 * (s + 1))) :
    s ∣ 1 + k * b * (b - 1) := by
  have h' : s ∣ 4 + k * (b * 2) * (b * 2 - 2) := by
    apply affine_constant_at_zero (slope := 1)
    simpa only [one_mul] using h
  have hscaled : s ∣ 4 * (1 + k * b * (b - 1)) := by
    convert h' using 1
    ring
  obtain ⟨j, hj⟩ := hs
  obtain ⟨w, hw⟩ := hscaled
  let x := 1 + k * b * (b - 1)
  change s ∣ x
  have hw' : 4 * x = s * w := hw
  refine ⟨j ^ 2 * w + (2 - s) * x, ?_⟩
  calc
    x = j ^ 2 * (4 * x) + s * ((2 - s) * x) := by rw [hj]; ring
    _ = _ := by rw [hw']; ring

/-- The alternate verifier's exact quadratic in the last power `x`. -/
theorem affine_power_quadratic {m s x b v a k c : ℤ}
    (ha : v * a = s * x + c)
    (heq : (m * x) ^ 2 - 1 = k * (b * a) * (b * a - 1)) :
    ((m * v) ^ 2 - k * (b * s) ^ 2) * x ^ 2 - k * (b * s) * (2 * (b * c) - v) * x -
      (v ^ 2 + k * (b * c) * (b * c - v)) = 0 := by
  have hscaled : v ^ 2 * ((m * x) ^ 2 - 1) =
      k * (b * (s * x + c)) * (b * (s * x + c) - v) := by
    rw [heq, ← ha]
    ring
  linear_combination hscaled

#print axioms mixed_pair_bounds
#print axioms neighboring_power_ratio
#print axioms bernoulli_prime_cutoff
#print axioms affine_constant_at_zero
#print axioms affine_even_residue
#print axioms affine_power_quadratic

end Ordowski224
