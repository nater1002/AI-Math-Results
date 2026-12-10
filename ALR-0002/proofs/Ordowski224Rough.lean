import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- The two rational density bounds force the quotient into a unit interval
on either side of the limiting square. -/
theorem rough_quotient_window {r B w K : ℚ} (hr : 2 ≤ r) (hB : 1 ≤ B)
    (hw : 2*r*(B+1)+1 ≤ w)
    (hlo : B*(1-2*r/w) < K) (hhi : K < B/(1-2*r/w-4/w^2)) :
    B-1 < K ∧ K < B+1 := by
  have hw0 : 0 < w := by nlinarith
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < B+1 := by positivity
  have hp : 4*(B+1) ≤ w := by
    nlinarith only [hw, mul_nonneg (show 0 ≤ 2*r-4 by linarith) hB1.le]
  have hs : (B+1)*(2*r*w+4) ≤ w^2 := by
    nlinarith only [hp, mul_nonneg
      (show 0 ≤ w-2*r*(B+1)-1 by linarith) hw0.le]
  have hfrac : (2*r/w+4/w^2)*(B+1) ≤ 1 := by
    calc
      _ = ((B+1)*(2*r*w+4))/w^2 := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).mpr hs
  have hsimple : (2*r/w)*(B+1) ≤ 1 := by
    have hplus : 0 ≤ (4/w^2)*(B+1) := by positivity
    nlinarith only [hfrac, hplus]
  have hleft : B*(2*r/w) < 1 := by
    have hpos : 0 < 2*r/w := by positivity
    nlinarith only [hsimple, hpos]
  have hden : 0 < 1-2*r/w-4/w^2 := by
    by_contra! h
    have hneg := mul_nonpos_of_nonpos_of_nonneg h hB1.le
    nlinarith only [hfrac, hneg, hB0]
  refine ⟨by nlinarith only [hleft, hlo], hhi.trans_le ?_⟩
  apply (div_le_iff₀ hden).mpr
  nlinarith only [hfrac]

#print axioms rough_quotient_window

end Ordowski224
