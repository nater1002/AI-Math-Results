import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- A solution with quotient `k` forces `k(k-4)` to be a square modulo the
square of every divisor of the original modulus. -/
theorem discriminant_obstruction {n a k d : ℤ}
    (heq : n ^ 2 - 1 = k * a * (a - 1)) (hd : d ∣ n) :
    d ^ 2 ∣ (k * (2 * a - 1)) ^ 2 - k * (k - 4) := by
  obtain ⟨b, rfl⟩ := hd
  refine ⟨4 * k * b ^ 2, ?_⟩
  calc
    _ = 4 * k * (k * a * (a - 1) + 1) := by ring
    _ = d ^ 2 * (4 * k * b ^ 2) := by rw [← heq]; ring

/-- Eliminate the power `x` from the congruence, using the affine formula
`v * a = p * x + c` for its contribution to the square count. -/
theorem affine_count_obstruction {p x v a c m b k : ℤ}
    (hx : p ∣ x) (ha : v * a = p * x + c)
    (heq : (m * x) ^ 2 - 1 = k * (b * a) * (b * a - 1)) :
    p * x ∣ v ^ 2 + k * (b * c) * (b * c - v) := by
  have hscaled : v ^ 2 * ((m * x) ^ 2 - 1) =
      k * (b * (p * x + c)) * (b * (p * x + c) - v) := by
    rw [heq, ← ha]
    ring
  obtain ⟨y, hy⟩ := hx
  refine ⟨v ^ 2 * m ^ 2 * y - k * b * (2 * b * c - v + b * (p * x)), ?_⟩
  calc
    _ = v ^ 2 + k * (b * (p * x + c)) * (b * (p * x + c) - v) -
          k * b * (p * x) * (2 * b * c - v + b * (p * x)) := by ring
    _ = v ^ 2 * m ^ 2 * (x * x) -
          k * b * (p * x) * (2 * b * c - v + b * (p * x)) := by rw [← hscaled]; ring
    _ = _ := by
      rw [show x * x = p * x * y by calc
        x * x = x * (p * y) := congrArg (x * ·) hy
        _ = p * x * y := by ring]
      ring

/-- The first-power alternative reduces to a single quadratic in the prime. -/
theorem first_power_quadratic {p a m b k : ℤ} (ha : 2 * a = p + 1)
    (heq : (m * p) ^ 2 - 1 = k * (b * a) * (b * a - 1)) :
    (4 * m ^ 2 - k * b ^ 2) * p ^ 2 - 2 * k * b * (b - 1) * p -
      (4 + k * b * (b - 2)) = 0 := by
  have hscaled : 4 * ((m * p) ^ 2 - 1) = k * (b * (p + 1)) * (b * (p + 1) - 2) := by
    rw [heq, ← ha]
    ring
  calc
    _ = 4 * ((m * p) ^ 2 - 1) - k * (b * (p + 1)) * (b * (p + 1) - 2) := by ring
    _ = 0 := sub_eq_zero.mpr hscaled

/-- The polynomial used to sieve the last two primes in the squarefree case. -/
theorem two_first_powers_equation {m b r s a k : ℤ}
    (hcount : 4 * a = b * (r + 1) * (s + 1))
    (heq : (m * r * s) ^ 2 - 1 = k * a * (a - 1)) :
    16 * ((m * r * s) ^ 2 - 1) = k * (b * (r + 1) * (s + 1)) * (b * (r + 1) * (s + 1) - 4) := by
  rw [heq, ← hcount]
  ring

/-- A square quotient above four is impossible when the original modulus is large. -/
theorem square_quotient_bound {n a t : ℤ} (hn : 0 < n) (ha : 0 < a) (ht : 2 < t)
    (heq : n ^ 2 - 1 = t ^ 2 * a * (a - 1)) : 4 * n < t ^ 2 - 4 := by
  let x := t * (2 * a - 1)
  have hx : 0 < x := mul_pos (by omega) (by omega)
  have hsum : 0 < x + 2 * n := by omega
  have hprod : (x - 2 * n) * (x + 2 * n) = t ^ 2 - 4 := by
    dsimp [x]
    linear_combination -4 * heq
  have ht2 : 0 < t ^ 2 - 4 := by nlinarith [mul_pos (show 0 < t - 2 by omega) (show 0 < t + 2 by omega)]
  have hdiff : 0 < x - 2 * n := by
    by_contra! h
    have hcontra := mul_nonpos_of_nonpos_of_nonneg h hsum.le
    rw [hprod] at hcontra
    exact ht2.not_ge hcontra
  have hmul := mul_nonneg (show 0 ≤ x - 2 * n - 1 by omega) hsum.le
  nlinarith only [hprod, hdiff, hmul]

private theorem quotient_ratio_bounds {n a k : ℚ} (ha : 1 < a) (hn : a < n ^ 2)
    (heq : n ^ 2 - 1 = k * a * (a - 1)) :
    (n / a) ^ 2 < k ∧ k < (n / a * (1 + 1 / (2 * (a - 1)))) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hb : 0 < a - 1 := by linarith
  have hab : 0 < a * (a - 1) := mul_pos ha0 hb
  have hk : k = (n ^ 2 - 1) / (a * (a - 1)) :=
    (eq_div_iff hab.ne').mpr (by linarith only [heq, show k * (a * (a - 1)) = k * a * (a - 1) by ring])
  constructor
  · rw [hk, div_pow]
    apply (div_lt_div_iff₀ (sq_pos_of_pos ha0) hab).mpr
    nlinarith only [mul_pos ha0 (sub_pos.mpr hn)]
  · calc
      k < n ^ 2 / (a * (a - 1)) := by rw [hk]; exact div_lt_div_of_pos_right (by linarith) hab
      _ = (n / a) ^ 2 * (1 + 1 / (a - 1)) := by field_simp; ring
      _ ≤ _ := by
        have h : (1 + 1 / (2 * (a - 1))) ^ 2 =
            1 + 1 / (a - 1) + (1 / (2 * (a - 1))) ^ 2 := by field_simp; ring
        rw [mul_pow, h]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

/-- Window for the last prime when its exponent is one, expressed using
`scale = 2 * coreModulus / coreCount` and `b = coreCount`. -/
theorem first_power_window {n a k scale p b : ℚ}
    (hp : 0 < p) (hb : 2 ≤ b) (hs : 0 < scale) (ha : 1 < a) (hn : a < n ^ 2)
    (hcount : 2 * a = b * (p + 1)) (hratio : n / a = scale * (p / (p + 1)))
    (heq : n ^ 2 - 1 = k * a * (a - 1)) :
    (scale * (p / (p + 1))) ^ 2 < k ∧
      k < (scale * ((b * p + 1) / (b * (p + 1)))) ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hab : 0 < b * (p + 1) - 2 := by rw [← hcount]; linarith
  have hden : 2 * (a - 1) = b * (p + 1) - 2 := by linarith
  have hbound := quotient_ratio_bounds ha hn heq
  rw [hratio, hden] at hbound
  refine ⟨hbound.1, hbound.2.trans_le ?_⟩
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [← sub_nonneg]
  have hid : (b * p + 1) / (b * (p + 1)) - p / (p + 1) * (1 + 1 / (b * (p + 1) - 2)) =
      (b - 2) / (b * (p + 1) * (b * (p + 1) - 2)) := by field_simp; ring
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr hb) (by positivity)

/-- Window for the last prime when its exponent is at least two. The square-count
formula gives `delta = correction / p^(e+1)` and `scale = 2 * coreModulus / coreCount`. -/
theorem higher_power_window {n a k scale p delta : ℚ}
    (hp : 7 ≤ p) (hs : 0 < scale) (ha : 1 < a) (hn : a < n ^ 2)
    (hcount : p ^ 2 ≤ 2 * (a - 1)) (hdelta : 0 ≤ delta)
    (hcorrection : delta ≤ (p + 2) / p ^ 3)
    (hratio : n / a = scale * (1 + 1 / p) / (1 + delta))
    (heq : n ^ 2 - 1 = k * a * (a - 1)) :
    (scale * (1 + 1 / (p + 2))) ^ 2 < k ∧
      k < (scale * (1 + 1 / (p - 2))) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hp6 : 0 < p - 6 := by linarith
  have hd : 0 < 1 + delta := by linarith
  have hbound := quotient_ratio_bounds ha hn heq
  constructor
  · refine lt_trans ?_ hbound.1
    refine pow_lt_pow_left₀ ?_ (by positivity) (by decide : (2 : ℕ) ≠ 0)
    rw [hratio, lt_div_iff₀ hd, mul_assoc]
    apply mul_lt_mul_of_pos_left _ hs
    have hid : 1 + 1 / p - (1 + 1 / (p + 2)) * (1 + (p + 2) / p ^ 3) =
        ((p - 6) * (p + 1)) / (p ^ 3 * (p + 2)) := by field_simp; ring
    have hstrict : (1 + 1 / (p + 2)) * (1 + (p + 2) / p ^ 3) < 1 + 1 / p := by
      rw [← sub_pos, hid]
      positivity
    exact (mul_le_mul_of_nonneg_left (by linarith only [hcorrection]) (by positivity)).trans_lt hstrict
  · refine hbound.2.trans ?_
    refine pow_lt_pow_left₀ ?_ (by rw [hratio]; positivity) (by decide : (2 : ℕ) ≠ 0)
    have hlo : n / a ≤ scale * (1 + 1 / p) := by
      rw [hratio]
      exact div_le_self (by positivity) (by linarith)
    have hi : 1 + 1 / (2 * (a - 1)) ≤ 1 + 1 / p ^ 2 :=
      add_le_add_right (one_div_le_one_div_of_le (by positivity) hcount) 1
    refine (mul_le_mul hlo hi (by positivity) (by positivity)).trans_lt ?_
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ hs
    have hid : 1 + 1 / (p - 2) - (1 + 1 / p) * (1 + 1 / p ^ 2) =
        (p ^ 2 + p + 2) / (p ^ 3 * (p - 2)) := by field_simp; ring
    rw [← sub_pos, hid]
    positivity

#print axioms discriminant_obstruction
#print axioms affine_count_obstruction
#print axioms first_power_quadratic
#print axioms two_first_powers_equation
#print axioms square_quotient_bound
#print axioms first_power_window
#print axioms higher_power_window

end Ordowski224
