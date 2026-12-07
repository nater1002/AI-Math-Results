import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

/-- A sufficiently large square count cannot bridge an integral quotient gap
when the limiting squared ratio lies below the desired quotient. -/
theorem quotient_tail_upper_of_count {F H A : ℚ} (hF : 0 ≤ F)
    (hgap : F + 1 ≤ H) (hcount : F < A - 1) :
    F * (1 + 1/(A-1)) < H := by
  have hpos : 0 < A - 1 := hF.trans_lt hcount
  have hdiv : F/(A-1) < 1 := (div_lt_iff₀ hpos).mpr (by simpa using hcount)
  have heq : F * (1 + 1/(A-1)) = F + F/(A-1) := by ring
  rw [heq]
  linarith only [hgap,hdiv]

#print axioms quotient_tail_upper_of_count

end Ordowski224
