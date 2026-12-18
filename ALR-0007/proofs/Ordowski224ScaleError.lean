import Ordowski224ScalePath

set_option autoImplicit false

namespace Ordowski224.Scales

variable {N S K m : ℕ} {a b c : Point} {t L C : ℚ} {e : Atom}

theorem error_nneg (S K : ℕ) (a : Point) : 0 ≤ error S K a := by
  unfold error
  positivity

theorem error_exact (S K : ℕ) (a : Point) :
    error S K a * (a.v:ℚ)^2 = (|norm S K a|:ℤ) := by
  have hv := a.hv
  unfold error
  field_simp

private theorem atom_difference (e : Atom) :
    |(e.w:ℤ)^2-(e.z:ℤ)^2| ≤ 3*(e.x:ℤ)*e.d := by
  have hd : (e.d:ℤ) ≤ e.x := by exact_mod_cast e.hdx
  have hp : (0:ℤ) < e.d := by exact_mod_cast e.hd
  rcases e.hdir with ⟨hz,hw⟩|⟨hz,hw⟩ <;>
    rw [hz,hw] <;> push_cast <;> rw [abs_le] <;> constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left hd hp.le]

private theorem Move.abs_step (h : Move a b e) (S K : ℕ) :
    (e.z:ℤ)^2 * |norm S K a| ≤
    (e.g:ℤ)^2 * |norm S K b| + 3*(e.x:ℤ)*e.d*(right K a) := by
  have he : (e.z:ℤ)^2 * norm S K a =
      (e.g:ℤ)^2 * norm S K b + ((e.w:ℤ)^2-(e.z:ℤ)^2) * right K a := by
    unfold norm
    linear_combination -(h.left_eq S) + (h.right_eq K)
  have hr : 0 ≤ right K a := by unfold right; positivity
  calc
    _ = |(e.z:ℤ)^2 * norm S K a| := by rw [abs_mul,abs_of_nonneg (sq_nonneg (e.z:ℤ))]
    _ ≤ _ := by
      rw [he]
      apply le_trans (abs_add_le _ _)
      rw [abs_mul,abs_of_nonneg (sq_nonneg (e.g:ℤ)),abs_mul,abs_of_nonneg hr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (atom_difference e) hr)

theorem Move.error_shift (h : Move a b e) (S K : ℕ) :
    error S K a * e.scale ≤ 4 * (error S K b * e.scale) + 3*K := by
  have hx : (0:ℚ) < e.x := by exact_mod_cast e.xpos
  have hd := e.dpos
  have hv : (0:ℚ) < a.v := by exact_mod_cast a.hv
  have hz : (e.x:ℚ) ≤ e.z := by exact_mod_cast e.zlo
  have hp := hx.trans_le hz
  have h0 : (e.z:ℚ)^2 * (error S K a * (a.v:ℚ)^2) ≤
      (e.g:ℚ)^2 * (error S K b * (b.v:ℚ)^2) +
      3*(e.x:ℚ)*e.d*(K*(a.v:ℚ)^2) := by
    rw [error_exact,error_exact]
    have hh := h.abs_step S K
    unfold right at hh
    exact_mod_cast hh
  have h1 : (e.g:ℚ)^2 * (error S K b * (b.v:ℚ)^2) =
      (e.w:ℚ)^2 * (error S K b * (a.v:ℚ)^2) := by
    have hu : (b.v:ℚ)*e.g = a.v*(e.w:ℚ) := by exact_mod_cast h.2
    have h2 := congrArg (fun z : ℚ => z^2) hu
    linear_combination (error S K b)*h2
  rw [h1] at h0
  have h2 : (e.w:ℚ)^2 ≤ 4*(e.z:ℚ)^2 := by
    have h3 : (e.w:ℚ) ≤ 2*(e.z:ℚ) := by
      exact_mod_cast (by have := e.whi; have := e.zlo; have := e.hdx; omega : e.w ≤ 2*e.z)
    nlinarith only [pow_le_pow_left₀ (by positivity) h3 2]
  have h3 := pow_le_pow_left₀ hx.le hz 2
  have he := error_nneg S K b
  rw [Atom.scale]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < e.d)
  rw [mul_assoc,div_mul_cancel₀ _ hd.ne',add_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ hd.ne']
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < (a.v:ℚ)^2*(e.z:ℚ)^2)
  nlinarith only [mul_le_mul_of_nonneg_right h0 hx.le,
    mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ error S K b * (a.v:ℚ)^2 * e.x),
    mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℚ) ≤ 3*e.d*K*(a.v:ℚ)^2)]

theorem Path.error_bound (p : Path N t a c m) (ht : t ≤ N)
    (hk : (K:ℚ) ≤ C) (hend : error S K c * N ≤ C) :
    error S K a * t ≤ 8^m*C := by
  have hc : 0 ≤ C := (Nat.cast_nonneg K).trans hk
  induction p with
  | nil t a =>
    rw [pow_zero,one_mul]
    exact (mul_le_mul_of_nonneg_left ht (error_nneg _ _ _)).trans hend
  | @cons t a b c n e hm hs hn _ ih =>
    have h1 := (mul_le_mul_of_nonneg_left hs (error_nneg S K a)).trans (hm.error_shift S K)
    have h2 := ih hn hend
    have h3 := one_le_pow₀ (n := n) (by norm_num : (1:ℚ) ≤ 8)
    rw [pow_succ]
    nlinarith only [h1,h2,h3,hk,hc]

theorem Path.walk (p : Path N t a c m) (hK : ¬ IsSquare K) (hk : (K:ℚ) ≤ C)
    (hend : error S K c * N ≤ C) (hL : 1 ≤ L) (hl : 8^m*C ≤ L) :
    Walk S K L a c m := by
  have hc : 0 ≤ C := (Nat.cast_nonneg K).trans hk
  induction p with
  | nil => exact .nil _
  | @cons t a b c n e hm _ hn q ih =>
    have cur := ((Path.cons e hm le_rfl hn q).error_bound hn hk hend).trans hl
    have h1 : e.scale * ((|norm S K a|:ℤ):ℚ) ≤ L * (a.v:ℚ)^2 := by
      rw [← error_exact]
      nlinarith only [mul_le_mul_of_nonneg_right cur (sq_nonneg (a.v:ℚ))]
    have h2 : 100*e.scale*((|norm S K a|:ℤ):ℚ) ≤ (weight L a)^2 := by
      unfold weight
      have h3 : 100*L ≤ (100*L)^2 := by nlinarith only [hL]
      nlinarith only [h1,mul_le_mul_of_nonneg_right h3 (sq_nonneg (a.v:ℚ))]
    have h4 : (8:ℚ)^n*C ≤ L := by
      apply le_trans _ hl
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) hc
    exact .cons ⟨e,hm,hL,norm_ne hK S a,h2⟩ (ih hend h4)

end Ordowski224.Scales
