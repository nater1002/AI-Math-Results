import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- The positive Pell equation used by the search, before any factorization. -/
theorem ordowski_pell_identity {n a k : ℤ}
    (h : n^2 - 1 = k*a*(a-1)) :
    (2*n)^2 - k*(2*a-1)^2 = 4-k := by
  linear_combination 4*h

/-- Every integral point has integral coordinates in two adjacent unimodular columns. -/
theorem integral_band_coordinates {p q u v x y : ℤ} (hdet : (p*v-q*u)^2 = 1) :
    ∃ a b : ℤ, x = a*p + b*u ∧ y = a*q + b*v ∧ |b| = |p*y-q*x| := by
  let det := p*v-q*u
  refine ⟨det*(x*v-y*u), det*(p*y-q*x), ?_, ?_, ?_⟩
  · dsimp [det]
    linear_combination -x*hdet
  · dsimp [det]
    linear_combination -y*hdet
  · have hd : det = 1 ∨ det = -1 := by
      have hz : (det-1)*(det+1) = 0 := by dsimp [det]; linear_combination hdet
      rcases mul_eq_zero.mp hz with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [abs_mul]
    rcases hd with h | h <;> simp [h]

/-- Every positive Pell point in the denominator band meets the exact search bound. -/
theorem pell_band_bound {p q x y k top : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hqy : q ≤ y) (hyt : y ≤ top) (hk : 4 ≤ k)
    (h : x^2-k*y^2 = 4-k) :
    |p*y-q*x| *p ≤ |p^2-k*q^2| *top + (k-4)*q := by
  have hy : 0 < y := lt_of_lt_of_le hq hqy
  have hk0 : 0 ≤ k-4 := sub_nonneg.mpr hk
  have ha := abs_nonneg (p*y-q*x)
  have hb := abs_nonneg (p^2-k*q^2)
  have hid : (p*y-q*x)*(p*y+q*x) = (p^2-k*q^2)*y^2 + (k-4)*q^2 := by
    linear_combination -q^2*h
  have htri := abs_add_le ((p^2-k*q^2)*y^2) ((k-4)*q^2)
  rw [← hid, abs_mul, abs_of_nonneg (show 0 ≤ p*y+q*x by positivity),
    abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_nonneg (mul_nonneg hk0 (sq_nonneg q))] at htri
  have h1 := mul_nonneg ha (mul_nonneg hq.le hx.le)
  have h2 := mul_nonneg (mul_nonneg hb hy.le) (sub_nonneg.mpr hyt)
  have h3 := mul_nonneg (mul_nonneg hk0 hq.le) (sub_nonneg.mpr hqy)
  exact le_of_mul_le_mul_right (show |p*y-q*x| *p*y ≤
    (|p^2-k*q^2| *top+(k-4)*q)*y by nlinarith only [htri,h1,h2,h3]) hy

/-- The perfect-square test for the remaining coordinate of the integral point. -/
theorem pell_band_discriminant {p q u v a b k : ℤ} (hdet : (p*v-q*u)^2 = 1)
    (h : (a*p+b*u)^2-k*(a*q+b*v)^2 = 4-k) :
    (a*(p^2-k*q^2) + b*(p*u-k*q*v))^2 = k*b^2 + (p^2-k*q^2)*(4-k) := by
  linear_combination (p^2-k*q^2)*h + k*b^2*hdet

#print axioms ordowski_pell_identity
#print axioms integral_band_coordinates
#print axioms pell_band_bound
#print axioms pell_band_discriminant

end Ordowski224
