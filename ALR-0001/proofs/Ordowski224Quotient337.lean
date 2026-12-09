import Ordowski224PellModular
import Ordowski224PowerRatio
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Ordowski224.PellCertificate

private theorem upper337_cap {x cap d : ℕ} {L U : ℚ} (hx : 0 < x) (hU : 0 < U)
    (hle : U ≤ L) (hwindow : 337 < (U*(1+1/(x:ℚ)))^d)
    (hbound : (L*(1+1/((cap:ℚ)+1)))^d ≤ 337) : x ≤ cap := by
  by_contra! h
  have hx' : (0:ℚ) < x := by exact_mod_cast hx
  have hcap : (cap:ℚ)+1 ≤ x := by exact_mod_cast h
  have hl : 0 ≤ U*(1+1/(x:ℚ)) := by positivity
  have hm := add_le_add_right (one_div_le_one_div_of_le
    (show (0:ℚ) < (cap:ℚ)+1 by positivity) hcap) 1
  have ht := mul_le_mul hle hm (show 0 ≤ 1+1/(x:ℚ) by positivity) (hU.le.trans hle)
  exact (not_lt_of_ge ((pow_le_pow_left₀ hl ht d).trans hbound)) hwindow

private theorem lower337_cap {x cap : ℕ} {L U : ℚ} (hL : 0 < L) (hle : L ≤ U)
    (hwindow : (U*((x:ℚ)/((x:ℚ)+1)))^2 < 337)
    (hbound : 337 ≤ (L*(((cap:ℚ)+1)/((cap:ℚ)+2)))^2) : x ≤ cap := by
  by_contra! h
  have hcap : (cap:ℚ)+1 ≤ x := by exact_mod_cast h
  have hm : ((cap:ℚ)+1)/((cap:ℚ)+2) ≤ (x:ℚ)/((x:ℚ)+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hcap]
  have ht := mul_le_mul hle hm (by positivity : (0:ℚ) ≤ ((cap:ℚ)+1)/((cap:ℚ)+2))
    (hL.le.trans hle)
  exact (not_lt_of_ge (hbound.trans (pow_le_pow_left₀ (by positivity) ht 2))) hwindow

def FirstScale (p a : ℕ) : ℚ := 16*PowerRatio p a

theorem coarse_p_bound337 {p q a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (ha : 2 ≤ a) (hwindow : 337 < (FirstScale p a*(1+1/(q:ℚ)))^2) : p < 15 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow := powerRatio_bounds hp (hp.odd_of_ne_two hp2) hp3 ha
  have huv : 0 < FirstScale p a := by unfold FirstScale; linarith only [hpow.1]
  by_contra! h
  have h15 : (15:ℚ) ≤ p := by exact_mod_cast h
  have hq15 : (15:ℚ) ≤ q := h15.trans (by exact_mod_cast hpq.le)
  have h₁ := add_le_add_right (one_div_le_one_div_of_le (by decide : (0:ℚ)<15) h15) 1
  have h₂ := add_le_add_right (one_div_le_one_div_of_le (by decide : (0:ℚ)<15) hq15) 1
  have h₃ : FirstScale p a ≤ 16*(1+1/(15:ℚ)) := by
    unfold FirstScale
    exact mul_le_mul_of_nonneg_left (hpow.2.le.trans h₁) (by decide)
  have hmul := mul_le_mul h₃ h₂ (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)) (by norm_num)
  have hel := pow_le_pow_left₀ (by positivity : 0 ≤ FirstScale p a*(1+1/(q:ℚ))) hmul 2
  exact (not_lt_of_ge (hel.trans (by norm_num))) hwindow

private theorem prime337_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp15 : p < 15) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
  have he : (List.range 15).filter (fun t => decide (t.Prime ∧ t ≠ 2)) = [3,5,7,11,13] := by decide +kernel
  have hm : p ∈ [3,5,7,11,13] := by
    rw [← he]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hp15, decide_eq_true ⟨hp,hp2⟩⟩
  simpa using hm

private theorem tail3 {a : ℕ} (ha : 3 ≤ a) : 216/11 ≤ FirstScale 3 a := by
  have h := powerRatio_tail (p := 3) (by decide) (by decide) (by decide) ha
  have he : (216:ℚ)/11 = 16*(((3:ℚ)+1)*(3:ℚ)^3/((3:ℚ)^4+2*3+1)) := by norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_left h (by decide)

private theorem tail5 {a : ℕ} (ha : 3 ≤ a) : 1000/53 ≤ FirstScale 5 a := by
  have h := powerRatio_tail (p := 5) (by decide) (by decide) (by decide) ha
  have he : (1000:ℚ)/53 = 16*(((5:ℚ)+1)*(5:ℚ)^3/((5:ℚ)^4+2*5+1)) := by norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_left h (by decide)

private theorem cap3_if_high {a q : ℕ} (ha : 3 ≤ a)
    (hlo : (FirstScale 3 a*((q:ℚ)/((q:ℚ)+1)))^2 < 337) : q ≤ 14 :=
  lower337_cap (by norm_num) (tail3 ha) hlo (by norm_num)

private theorem cap5_if_high {a q : ℕ} (ha : 3 ≤ a)
    (hlo : (FirstScale 5 a*((q:ℚ)/((q:ℚ)+1)))^2 < 337) : q ≤ 35 :=
  lower337_cap (by norm_num) (tail5 ha) hlo (by norm_num)

theorem coarse_q_bound337 {p q a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (ha : 2 ≤ a) (hlo : (FirstScale p a*((q:ℚ)/((q:ℚ)+1)))^2 < 337)
    (hhi : 337 < (FirstScale p a*(1+1/(q:ℚ)))^2) : q ≤ coarseQ337 p := by
  have hp15 := coarse_p_bound337 hp hp2 hpq ha hhi
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq0 : 0 < q := by omega
  have hb := powerRatio_bounds hp (hp.odd_of_ne_two hp2) hp3 ha
  have hU : 0 < FirstScale p a := by unfold FirstScale; linarith only [hb.1]
  have huLim : FirstScale p a ≤ 16*(1+1/(p:ℚ)) := by
    unfold FirstScale
    exact mul_le_mul_of_nonneg_left hb.2.le (by decide)
  rcases prime337_eq hp hp2 hp15 with rfl | rfl | rfl | rfl | rfl
  · by_cases he : a = 2
    · subst a
      have h : FirstScale 3 2 = 18 := by decide +kernel
      exact upper337_cap hq0 hU h.le hhi (by norm_num [coarseQ337])
    · exact (cap3_if_high (by omega) hlo).trans (by decide)
  · by_cases he : a = 2
    · subst a
      have h : FirstScale 5 2 = 200/11 := by decide +kernel
      exact upper337_cap hq0 hU h.le hhi (by norm_num [coarseQ337])
    · exact (cap5_if_high (by omega) hlo).trans (by decide)
  all_goals exact upper337_cap hq0 hU huLim hhi (by norm_num [coarseQ337])

private theorem upper337_r_cap {r cap : ℕ} {T : ℚ} (hr : 0 < r) (hT : 0 < T)
    (hwindow : 337 < (T*(1+1/(r:ℚ))^2)^2)
    (hbound : (T*(1+1/((cap:ℚ)+1))^2)^2 ≤ 337) : r ≤ cap := by
  by_contra! h
  have hr' : (0:ℚ) < r := by exact_mod_cast hr
  have hcap : (cap:ℚ)+1 ≤ r := by exact_mod_cast h
  have hm := add_le_add_right (one_div_le_one_div_of_le
    (show (0:ℚ) < (cap:ℚ)+1 by positivity) hcap) 1
  have hb := pow_le_pow_left₀ (show (0:ℚ) ≤ 1+1/(r:ℚ) by positivity) hm 2
  have ht := mul_le_mul_of_nonneg_left hb hT.le
  have hf := pow_le_pow_left₀ (show (0:ℚ) ≤ T*(1+1/(r:ℚ))^2 by positivity) ht 2
  exact (not_lt_of_ge (hf.trans hbound)) hwindow

theorem coarse_r_bound337 {p q r a : ℕ} (hr : 0 < r) (ha : 2 ≤ a)
    (hlo : (FirstScale p a*((q:ℚ)/((q:ℚ)+1)))^2 < 337)
    (hhi : 337 < (FirstScale p a*((q:ℚ)/((q:ℚ)+1))*(1+1/(r:ℚ))^2)^2) :
    coarseR337 p q = 0 ∨ r ≤ coarseR337 p q := by
  unfold coarseR337
  split
  · rename_i hpq
    obtain ⟨rfl,rfl⟩ := hpq
    have he : a = 2 := by
      by_contra ha'
      have h := cap3_if_high (by omega : 3 ≤ a) hlo
      omega
    subst a
    have ht : FirstScale 3 2*(((19:ℕ):ℚ)/(((19:ℕ):ℚ)+1)) = 171/10 := by decide +kernel
    rw [ht] at hhi
    exact Or.inr (upper337_r_cap hr (by norm_num) hhi (by norm_num))
  · split
    · rename_i hpq
      obtain ⟨rfl,rfl⟩ := hpq
      have he : a = 2 := by
        by_contra ha'
        have h := cap3_if_high (by omega : 3 ≤ a) hlo
        omega
      subst a
      have ht : FirstScale 3 2*(((31:ℕ):ℚ)/(((31:ℕ):ℚ)+1)) = 279/16 := by decide +kernel
      rw [ht] at hhi
      exact Or.inr (upper337_r_cap hr (by norm_num) hhi (by norm_num))
    · split
      · rename_i hpq
        obtain ⟨rfl,rfl⟩ := hpq
        have he : a = 2 := by
          by_contra ha'
          have h := cap5_if_high (by omega : 3 ≤ a) hlo
          omega
        subst a
        have ht : FirstScale 5 2*(((61:ℕ):ℚ)/(((61:ℕ):ℚ)+1)) = 6100/341 := by decide +kernel
        rw [ht] at hhi
        exact Or.inr (upper337_r_cap hr (by norm_num) hhi (by norm_num))
      · exact Or.inl rfl

#print axioms coarse_p_bound337
#print axioms coarse_q_bound337
#print axioms coarse_r_bound337

end Ordowski224.PellCertificate
