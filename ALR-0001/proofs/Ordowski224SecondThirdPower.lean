import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- A uniform scale bound for the two interior repeated primes. -/
theorem two_interior_scale {p : ℚ} (hp : p = 3 ∨ p = 5 ∨ 7 ≤ p) :
    (16*p/(p+1))*((p+3)/(p+2))*((p+5)/(p+4)) < 17 := by
  rcases hp with rfl | rfl | hp
  · norm_num
  · norm_num
  · have hp1 : 0 < p + 1 := by linarith
    have hp2 : 0 < p + 2 := by linarith
    have hp4 : 0 < p + 4 := by linarith
    have hgap : 0 < p^3 - 9*p^2 - 2*p + 136 := by
      calc
        0 < (p-7)^3 + 12*(p-7)^2 + 19*(p-7) + 24 := by
          have : 0 ≤ p - 7 := sub_nonneg.mpr hp
          positivity
        _ = _ := by ring
    have hid : 17 - (16*p/(p+1))*((p+3)/(p+2))*((p+5)/(p+4)) =
        (p^3 - 9*p^2 - 2*p + 136)/((p+1)*(p+2)*(p+4)) := by
      field_simp
      ring
    rw [← sub_pos, hid]
    positivity

#print axioms two_interior_scale

end Ordowski224
