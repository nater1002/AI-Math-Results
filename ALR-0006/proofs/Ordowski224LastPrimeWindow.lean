import Ordowski224PowerRatio

set_option autoImplicit false

namespace Ordowski224

private theorem first_ratio_window {s : ℚ} (hs : 5 ≤ s) :
    1-2/s ≤ (s/(s+1))^2 ∧ (s/(s+1))^2 ≤ 1-2/(s+2) := by
  have hp : 0 < s := by linarith
  have h1 : 0 < s+1 := by linarith
  have h2 : 0 < s+2 := by linarith
  rw [div_pow, show 1-2/s = (s-2)/s by field_simp,
    show 1-2/(s+2) = s/(s+2) by field_simp; ring]
  exact ⟨(div_le_div_iff₀ hp (by positivity)).mpr (by nlinarith only [hs]),
    (div_le_div_iff₀ (by positivity) h2).mpr (by nlinarith only [hs])⟩

/-- Invert the density comparison for a last prime appearing at exponent one.
The resulting inequalities are linear in the last prime. -/
theorem last_first_power_window {s L U V δ : ℚ} (hs : 5 ≤ s) (hL : 0 ≤ L)
    (hLV : L ≤ V) (hVU : V ≤ U) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hLow : 1-δ/s < V*(s/(s+1))^2) (hHigh : V*(s/(s+1))^2 < 1) :
    1 < U ∧ 2*(U-δ) < (U-1)*(s+2) ∧ (L-1)*s < 2*L := by
  have hp : 0 < s := by linarith
  have h2 : 0 < s+2 := by linarith
  have hU : 0 ≤ U := hL.trans (hLV.trans hVU)
  obtain ⟨hrL,hrU⟩ := first_ratio_window hs
  have hvu := mul_le_mul_of_nonneg_right hVU (sq_nonneg (s/(s+1)))
  have hle := hvu.trans (mul_le_mul_of_nonneg_left hrU hU)
  have hδs : δ/s ≤ 2*δ/(s+2) := (div_le_div_iff₀ hp h2).mpr (by
    nlinarith only [mul_nonneg hδ (show 0 ≤ s-2 by linarith)])
  have huv : 1-2*δ/(s+2) < U*(1-2/(s+2)) := by linarith only [hδs,hLow.trans_le hle]
  have hclear : 2*(U-δ) < (U-1)*(s+2) := by
    have hm := mul_lt_mul_of_pos_right huv h2
    have hh : (s+2)* (2*δ/(s+2)) = 2*δ := by field_simp
    have hh' : (s+2)* (2/(s+2)) = 2 := by field_simp
    calc
      _ = (1-2*δ/(s+2))*(s+2)-((s+2)-2*U) := by
        linear_combination hh
      _ < U*(1-2/(s+2))*(s+2)-((s+2)-2*U) := sub_lt_sub_right hm _
      _ = _ := by linear_combination -U*hh'
  have hU1 : 1 < U := by
    by_contra! h
    have hδ' : δ/s < 1/s := div_lt_div_of_pos_right hδ1 hp
    have hx : 1-2/(s+2) ≤ 1-1/s := by
      have hy : 1/s ≤ 2/(s+2) := (div_le_div_iff₀ hp h2).mpr (by linarith)
      linarith
    have hV : V*(s/(s+1))^2 ≤ (s/(s+1))^2 := by
      simpa using mul_le_mul_of_nonneg_right (hVU.trans h) (sq_nonneg (s/(s+1)))
    have hbound := hV.trans (hrU.trans hx)
    linarith only [hLow,hbound,hδ']
  have hmul := (mul_le_mul_of_nonneg_left hrL hL).trans
    (mul_le_mul_of_nonneg_right hLV (sq_nonneg (s/(s+1))))
  have hup := mul_lt_mul_of_pos_right (hmul.trans_lt hHigh) hp
  have hcalc : L*(1-2/s)*s = L*(s-2) := by field_simp
  rw [hcalc] at hup
  exact ⟨hU1,hclear,by nlinarith only [hup]⟩

theorem last_repeated_ratio_bounds {s : ℚ} (hs : 5 ≤ s) :
    1+2/(s+2) ≤ (s^2/(s^2-s+2))^2 ∧ ((s+1)/s)^2 ≤ 1+2/(s-1) := by
  have hp : 0 < s := by linarith
  have h1 : 0 < s-1 := by linarith
  have h2 : 0 < s+2 := by linarith
  have hden : 0 < s^2-s+2 := by
    nlinarith only [mul_nonneg hp.le h1.le]
  rw [div_pow,div_pow,show 1+2/(s+2) = (s+4)/(s+2) by field_simp; ring,
    show 1+2/(s-1) = (s+1)/(s-1) by field_simp; ring]
  constructor
  · apply (div_le_div_iff₀ h2 (by positivity)).mpr
    have ht : 0 ≤ s-5 := by linarith
    have hh : 0 ≤ 3*(s-5)^3+29*(s-5)^2+77*(s-5)+19 := by positivity
    nlinarith only [hh]
  · apply (div_le_div_iff₀ (by positivity) h1).mpr
    nlinarith only [sq_nonneg s,hp]

theorem repeated_prime_last_ratio {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e) :
    1+2/((p:ℚ)+2) ≤ PowerRatio p e ^ 2 ∧ PowerRatio p e ^ 2 ≤ 1+2/((p:ℚ)-1) := by
  have hp3 : 3 ≤ p := by omega
  have ho := hp.odd_of_ne_two (by omega)
  have hpq : (5:ℚ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0:ℚ) < p := by linarith
  obtain ⟨hl,hu⟩ := last_repeated_ratio_bounds hpq
  have hbase := (powerRatio_bounds hp ho hp3 (le_refl 2)).1
  rw [← powerRatio_eq_two hp ho hp3] at hl
  have hmono := pow_le_pow_left₀ (show 0 ≤ PowerRatio p 2 by linarith)
    (powerRatio_monotone hp ho hp3 he) 2
  have hb := powerRatio_bounds hp ho hp3 he
  have hu' : PowerRatio p e ≤ ((p:ℚ)+1)/p := by
    rw [show ((p:ℚ)+1)/p = 1+1/(p:ℚ) by field_simp]
    exact hb.2.le
  exact ⟨hl.trans hmono, (pow_le_pow_left₀ (by linarith [hb.1]) hu' 2).trans hu⟩

/-- Invert the density comparison for the remaining repeated-prime factors. -/
theorem last_repeated_window {s L U V R : ℚ} (hs : 5 ≤ s) (hL : 0 ≤ L)
    (hLV : L ≤ V) (hVU : V ≤ U) (hU : 1/2 ≤ U)
    (hRL : 1+2/(s+2) ≤ R) (hRU : R ≤ 1+2/(s-1))
    (hLow : 1-1/s^2 < V*R) (hHigh : V*R < 1) :
    L < 1 ∧ 2*L < (1-L)*(s+2) ∧ (1-U)*(s-2) < 2*U := by
  have hp : 0 < s := by linarith
  have h1 : 0 < s-1 := by linarith
  have h2 : 0 < s-2 := by linarith
  have hPlus : 0 < s+2 := by linarith
  have hg : 1 ≤ R := (le_add_of_nonneg_right (by positivity)).trans hRL
  have hg0 : 0 ≤ R := (by norm_num : (0:ℚ) ≤ 1).trans hg
  have hhL := (mul_le_mul_of_nonneg_right hLV hg0).trans_lt hHigh
  have hL1 := (le_mul_of_one_le_right hL hg).trans_lt hhL
  have hmain := (mul_le_mul_of_nonneg_left hRL hL).trans_lt hhL
  have hcleared := mul_lt_mul_of_pos_right hmain hPlus
  have hEq : L*(1+2/(s+2))*(s+2) = L*(s+4) := by field_simp; ring
  rw [hEq,one_mul] at hcleared
  have hupper := (mul_le_mul_of_nonneg_right hVU hg0).trans
    (mul_le_mul_of_nonneg_left hRU (show 0 ≤ U by linarith))
  have hfirst : 1 < U*(1+2/(s-1))+1/s^2 := by linarith only [hLow.trans_le hupper]
  have haux : 1/s^2 ≤ (2*U)/((s-1)*(s-2)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ 2*U by linarith) (sq_nonneg s)
    nlinarith only [hm,hs]
  have hsum : U*(1+2/(s-1)) + (2*U)/((s-1)*(s-2)) = U*(1+2/(s-2)) := by
    field_simp; ring
  have hstrong : 1 < U*(1+2/(s-2)) := by linarith only [hfirst,haux,hsum]
  have hprop := mul_lt_mul_of_pos_right hstrong h2
  have hE : U*(1+2/(s-2))*(s-2) = U*s := by field_simp; ring
  rw [hE,one_mul] at hprop
  exact ⟨hL1,by nlinarith only [hcleared],by nlinarith only [hprop]⟩

#print axioms last_first_power_window
#print axioms last_repeated_ratio_bounds
#print axioms repeated_prime_last_ratio
#print axioms last_repeated_window

end Ordowski224
