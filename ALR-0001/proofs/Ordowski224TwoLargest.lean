import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224

private theorem correction_fraction_lower {z h c : ℚ}
    (hz : 0 < z) (hzh : z ≤ h) (hc : 0 ≤ c) :
    1 - c/z ≤ h/(h+c) := by
  have hh := hz.trans_le hzh
  have hrecip := div_le_div_of_nonneg_left hc hz hzh
  refine (show 1 - c/z ≤ 1 - c/h by linarith).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < h+c)).mpr
  have hid : (1-c/h)*(h+c) = h - c*(c/h) := by
    calc
      _ = h + c - ((c/h)*h + c*(c/h)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hh.ne']; ring
  rw [hid]
  exact sub_le_self _ (by positivity)

/-- A uniform lower approximation to the product of two prime-power ratio corrections. -/
theorem paired_power_corrections {z h j c d : ℚ}
    (hz : 0 < z) (hh : z ≤ h) (hj : z ≤ j)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hdz : d ≤ z) :
    1 - (c+d)/z ≤ (h/(h+c))*(j/(j+d)) := by
  have hd1 : d/z ≤ 1 := (div_le_iff₀ hz).mpr (by simpa using hdz)
  rw [add_div]
  refine (show 1 - (c/z+d/z) ≤ (1-c/z)*(1-d/z) by
    nlinarith only [mul_nonneg (div_nonneg hc hz.le) (div_nonneg hd hz.le)]).trans ?_
  apply mul_le_mul (correction_fraction_lower hz hh hc) (correction_fraction_lower hz hj hd)
  · exact sub_nonneg.mpr hd1
  · have hh0 : 0 < h := hz.trans_le hh
    positivity

#print axioms paired_power_corrections

/-- For a retained prime power, either parity formula is affine in its base. -/
theorem last_power_affine {base power count slope intercept : ℤ}
    (h : 2*(base+1)*count = base*power + slope*base + intercept) :
    base*(power+slope-2*count) = 2*count-intercept := by
  linear_combination -h

#print axioms last_power_affine

end Ordowski224
