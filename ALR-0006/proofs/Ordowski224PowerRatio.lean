import Ordowski224PrimePower
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Ordowski224

def PowerRatio (p e : ℕ) : ℚ := (p:ℚ)^e/(2*(residueCount (p^e):ℚ))

private def Correction (p e : ℕ) : ℕ := if Even e then p+2 else 2*p+1

private theorem cast_count_formula {p e : ℕ} (hp : p.Prime) (ho : Odd p) :
    2*((p:ℚ)+1)*(residueCount (p^e):ℚ) = (p:ℚ)^e*p + (Correction p e:ℚ) := by
  have h : 2*(p+1)*residueCount (p^e) = p^(e+1)+Correction p e :=
    residueCount_odd_prime_power hp ho e
  have he := congrArg (fun a : ℕ => (a:ℚ)) h
  push_cast at he
  simpa [pow_succ] using he

private theorem correction_bounds {p e : ℕ} (hp : 3 ≤ p) :
    (p:ℚ)+2 ≤ Correction p e ∧ (Correction p e:ℚ) ≤ 2*p+1 := by
  unfold Correction
  split <;> push_cast <;> have hp' : (3:ℚ) ≤ p := by exact_mod_cast hp
  all_goals constructor <;> linarith

private theorem count_pos_rat (p e : ℕ) : (0:ℚ) < residueCount (p^e) := by
  exact_mod_cast residueCount_pos (p^e)

theorem powerRatio_bounds {p e : ℕ} (hp : p.Prime) (ho : Odd p) (hp3 : 3 ≤ p) (he : 2 ≤ e) :
    1 < PowerRatio p e ∧ PowerRatio p e < 1+1/(p:ℚ) := by
  have hp' : (3:ℚ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0:ℚ) < p := by linarith
  have hA := count_pos_rat p e
  have hC := correction_bounds (e := e) hp3
  have hf := cast_count_formula (e := e) hp ho
  have hm : (p:ℚ)^2 ≤ (p:ℚ)^e := pow_le_pow_right₀ (by linarith) he
  have hs : (2:ℚ)*p+1 < (p:ℚ)^2 := by
    nlinarith only [mul_nonneg (show (0:ℚ) ≤ p-3 by linarith) (show (0:ℚ) ≤ p+1 by positivity)]
  have hcmp := hC.2.trans_lt (hs.trans_le hm)
  constructor
  · unfold PowerRatio
    apply (lt_div_iff₀ (show (0:ℚ) < 2*(residueCount (p^e):ℚ) by positivity)).mpr
    apply lt_of_mul_lt_mul_right ?_ (show (0:ℚ) ≤ (p:ℚ)+1 by positivity)
    nlinarith only [hf,hcmp]
  · unfold PowerRatio
    rw [show (1:ℚ)+1/(p:ℚ) = ((p:ℚ)+1)/p by field_simp]
    apply (div_lt_div_iff₀ (by positivity) hp0).mpr
    nlinarith only [hf,hC.1,hp']

theorem powerRatio_two_count {p e : ℕ} (hp : p.Prime) (ho : Odd p) (hp3 : 3 ≤ p) (he : 2 ≤ e) :
    (p:ℚ)^2-p+2 ≤ 2*(residueCount (p^e):ℚ) := by
  have hp' : (3:ℚ) ≤ p := by exact_mod_cast hp3
  have hC := correction_bounds (e := e) hp3
  have hf := cast_count_formula (e := e) hp ho
  have hm : (p:ℚ)^2 ≤ (p:ℚ)^e := pow_le_pow_right₀ (by linarith) he
  have hmul := mul_le_mul_of_nonneg_right hm (show (0:ℚ) ≤ p by linarith)
  apply le_of_mul_le_mul_right ?_ (show (0:ℚ) < (p:ℚ)+1 by positivity)
  nlinarith only [hf,hC.1,hmul]

theorem powerRatio_tail_from {p e j : ℕ} (hp : p.Prime) (ho : Odd p) (hp3 : 3 ≤ p) (he : j ≤ e) :
    ((p:ℚ)+1)*(p:ℚ)^j/((p:ℚ)^(j+1)+2*p+1) ≤ PowerRatio p e := by
  have hp' : (3:ℚ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0:ℚ) < p := by linarith
  have hA := count_pos_rat p e
  have hC := correction_bounds (e := e) hp3
  have hf := cast_count_formula (e := e) hp ho
  have hm : (p:ℚ)^j ≤ (p:ℚ)^e := pow_le_pow_right₀ (by linarith) he
  have h1 := mul_le_mul_of_nonneg_right hC.2 (show (0:ℚ) ≤ (p:ℚ)^j by positivity)
  have h2 := mul_le_mul_of_nonneg_left hm (show (0:ℚ) ≤ 2*(p:ℚ)+1 by positivity)
  unfold PowerRatio
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh : ((p:ℚ)^j)*((2:ℚ)*((p:ℚ)+1)*(residueCount (p^e):ℚ)) =
      ((p:ℚ)^j)*((p:ℚ)^e*p+(Correction p e:ℚ)) := by rw [hf]
  have hpj : (p:ℚ)^(j+1) = (p:ℚ)^j*p := pow_succ _ _
  rw [hpj]
  nlinarith only [hh,h1,h2]

theorem powerRatio_tail {p e : ℕ} (hp : p.Prime) (ho : Odd p) (hp3 : 3 ≤ p) (he : 3 ≤ e) :
    ((p:ℚ)+1)*(p:ℚ)^3/((p:ℚ)^4+2*p+1) ≤ PowerRatio p e :=
  powerRatio_tail_from hp ho hp3 he

theorem powerRatio_eq_two {p : ℕ} (hp : p.Prime) (ho : Odd p) (hp3 : 3 ≤ p) :
    PowerRatio p 2 = (p:ℚ)^2/((p:ℚ)^2-p+2) := by
  have h3 : (3:ℚ) ≤ p := by exact_mod_cast hp3
  have hc := (cast_count_formula (e := 2) hp ho)
  norm_num [Correction, show Even (2:ℕ) by decide] at hc
  have hd : (p:ℚ)^2-p+2 = 2*(residueCount (p^2):ℚ) := by
    have he : ((p:ℚ)+1)*((p:ℚ)^2-p+2-2*(residueCount (p^2):ℚ)) = 0 := by
      nlinarith only [hc]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))
  rw [hd]
  rfl

/-- The exact ratio grows with the exponent, including across parity changes. -/
theorem powerRatio_monotone {p j e : ℕ} (hp : p.Prime) (ho : Odd p) (hp3 : 3 ≤ p)
    (he : j ≤ e) : PowerRatio p j ≤ PowerRatio p e := by
  rcases eq_or_lt_of_le he with rfl | hje
  · exact le_rfl
  have hpq : (3:ℚ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0:ℚ) ≤ p := by linarith
  have hCj := correction_bounds (e := j) hp3
  have hCe := correction_bounds (e := e) hp3
  have hCj0 : (0:ℚ) ≤ Correction p j := by linarith [hCj.1]
  have hdelta : (Correction p e:ℚ) ≤ p*(Correction p j:ℚ) :=
    hCe.2.trans ((show (2:ℚ)*p+1 ≤ p*((p:ℚ)+2) by nlinarith only [hpq,sq_nonneg ((p:ℚ)-1)]).trans
      (mul_le_mul_of_nonneg_left hCj.1 hp0))
  have hpow : ((p:ℚ)^j)*p ≤ (p:ℚ)^e := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hcross : (p:ℚ)^j*(Correction p e:ℚ) ≤ (p:ℚ)^e*(Correction p j:ℚ) :=
    (mul_le_mul_of_nonneg_left hdelta (by positivity)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow hCj0)
  have hfe := congrArg (fun x : ℚ => (p:ℚ)^j*x) (cast_count_formula (e := e) hp ho)
  have hfj := congrArg (fun x : ℚ => (p:ℚ)^e*x) (cast_count_formula (e := j) hp ho)
  unfold PowerRatio
  apply (div_le_div_iff₀ (by have := count_pos_rat p j; positivity)
    (by have := count_pos_rat p e; positivity)).mpr
  apply le_of_mul_le_mul_right ?_ (show (0:ℚ) < (p:ℚ)+1 by linarith)
  nlinarith only [hfe,hfj,hcross]

#print axioms powerRatio_bounds
#print axioms powerRatio_two_count
#print axioms powerRatio_tail_from
#print axioms powerRatio_tail
#print axioms powerRatio_eq_two
#print axioms powerRatio_monotone

end Ordowski224
