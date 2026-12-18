import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Ordowski224.Scales

/-- Integer numerators and denominators of the normalized count ratio.
    No reduction to lowest terms is assumed. -/
structure Point where
  u : ℕ
  v : ℕ
  hu : 0 < u
  hv : 0 < v

/-- One normalized local change, including the exact common denominator. -/
structure Atom where
  x : ℕ
  d : ℕ
  g : ℕ
  z : ℕ
  w : ℕ
  hd : 0 < d
  hdx : d ≤ x
  hdg : d ≤ g
  hsq : d^2 ≤ 5*g
  hxodd : Odd x
  hdodd : Odd d
  hdir : z = x ∧ w = x+d ∨ z = x+d ∧ w = x

def Move (a b : Point) (e : Atom) : Prop :=
  b.u*e.g = a.u*e.z ∧ b.v*e.g = a.v*e.w

theorem Atom.xpos (e : Atom) : 0 < e.x := e.hd.trans_le e.hdx
theorem Atom.gpos (e : Atom) : 0 < e.g := e.hd.trans_le e.hdg
theorem Atom.zlo (e : Atom) : e.x ≤ e.z := by
  rcases e.hdir with h|h <;> omega
theorem Atom.wlo (e : Atom) : e.x ≤ e.w := by
  rcases e.hdir with h|h <;> omega
theorem Atom.zhi (e : Atom) : e.z ≤ e.x+e.d := by
  rcases e.hdir with h|h <;> omega
theorem Atom.whi (e : Atom) : e.w ≤ e.x+e.d := by
  rcases e.hdir with h|h <;> omega

def left (S : ℕ) (a : Point) : ℤ := (S:ℤ)^2 * (a.u:ℤ)^2
def right (K : ℕ) (a : Point) : ℤ := (K:ℤ) * (a.v:ℤ)^2
def norm (S K : ℕ) (a : Point) : ℤ := left S a - right K a
def regular (S K : ℕ) (a b : Point) (e : Atom) : Prop :=
  4*(e.g:ℤ)^2*norm S K b ≠ (e.d:ℤ)^2*norm S K a

variable {a b c : Point} {e f : Atom} {S K : ℕ}

theorem Move.left_eq (h : Move a b e) (S : ℕ) :
    (e.g:ℤ)^2 * left S b = (e.z:ℤ)^2 * left S a := by
  have h1 := congrArg (fun q : ℕ => (q:ℤ)^2) h.1
  dsimp at h1
  unfold left
  linear_combination (S:ℤ)^2 * h1

theorem Move.right_eq (h : Move a b e) (K : ℕ) :
    (e.g:ℤ)^2 * right K b = (e.w:ℤ)^2 * right K a := by
  have h1 := congrArg (fun q : ℕ => (q:ℤ)^2) h.2
  dsimp at h1
  unfold right
  linear_combination (K:ℤ) * h1

theorem norm_ne (hK : ¬ IsSquare K) (S : ℕ) (a : Point) :
    norm S K a ≠ 0 := by
  intro he
  have h : (S*a.u)^2 = K*a.v^2 := by
    have h' := sub_eq_zero.mp he
    unfold left right at h'
    rw [mul_pow]
    exact_mod_cast h'
  have hdv : a.v^2 ∣ (S*a.u)^2 := ⟨K, h.trans (mul_comm _ _)⟩
  obtain ⟨k,hk⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdv
  apply hK
  refine ⟨k, Nat.mul_left_cancel (pow_pos a.hv 2) ?_⟩
  rw [hk,mul_pow] at h
  simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using h.symm

theorem step_identity (h : Move a b e) (S K : ℕ) :
    (2*(e.x:ℤ)+e.d) ∣
      4*(e.g:ℤ)^2*norm S K b - (e.d:ℤ)^2*norm S K a := by
  have hl := h.left_eq S
  have hr := h.right_eq K
  rcases e.hdir with ⟨hz,hw⟩|⟨hz,hw⟩
  · refine ⟨norm S K a * (2*(e.x:ℤ)-e.d) - 4*e.d*right K a, ?_⟩
    unfold norm
    rw [hz] at hl
    rw [hw] at hr
    push_cast at hr
    linear_combination 4*hl - 4*hr
  · refine ⟨norm S K a * (2*(e.x:ℤ)-e.d) + 4*e.d*left S a, ?_⟩
    unfold norm
    rw [hz] at hl
    rw [hw] at hr
    push_cast at hl
    linear_combination 4*hl - 4*hr

private theorem exceptional_eq (h : Move a b e) (he : ¬ regular S K a b e) :
    left S a * (4*(e.z:ℤ)^2-(e.d:ℤ)^2) =
      right K a * (4*(e.w:ℤ)^2-(e.d:ℤ)^2) := by
  have hi := not_ne_iff.mp he
  unfold norm at hi
  linear_combination hi - 4*(h.left_eq S) + 4*(h.right_eq K)

private theorem parity_impossible (e f : Atom)
    (h : (e.z:ℤ)^2*(4*(f.z:ℤ)^2-(f.d:ℤ)^2)*(4*(e.w:ℤ)^2-(e.d:ℤ)^2) =
      (e.w:ℤ)^2*(4*(f.w:ℤ)^2-(f.d:ℤ)^2)*(4*(e.z:ℤ)^2-(e.d:ℤ)^2)) : False := by
  have hh := congrArg (fun x : ℤ => (x : ZMod 2)) h
  obtain ⟨i,hi⟩ := e.hxodd
  obtain ⟨j,hj⟩ := e.hdodd
  obtain ⟨k,hk⟩ := f.hdodd
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  rcases e.hdir with ⟨hz,hw⟩|⟨hz,hw⟩ <;>
    rw [hz,hw,hi,hj,hk] at hh <;>
    dsimp at hh <;> push_cast at hh <;>
    simp only [h2,h4,zero_mul,zero_add,one_pow,one_mul,
      sub_eq_add_neg,neg_mul_neg,← one_add_one_eq_two] at hh <;>
    revert hh <;> decide

/-- The small exceptional residue can occur, but never twice in succession. -/
theorem next_regular (hS : 0 < S) (h : Move a b e) (j : Move b c f)
    (he : ¬ regular S K a b e) : regular S K b c f := by
  intro hf
  have hi := exceptional_eq h he
  have hj := exceptional_eq (S := S) (K := K) j (not_ne_iff.mpr hf)
  have hl := h.left_eq S
  have hr := h.right_eq K
  have hj' :
      left S a * (e.z:ℤ)^2 * (4*(f.z:ℤ)^2-(f.d:ℤ)^2) =
      right K a * (e.w:ℤ)^2 * (4*(f.w:ℤ)^2-(f.d:ℤ)^2) := by
    linear_combination (e.g:ℤ)^2*hj - (4*(f.z:ℤ)^2-(f.d:ℤ)^2)*hl +
      (4*(f.w:ℤ)^2-(f.d:ℤ)^2)*hr
  apply parity_impossible e f
  have hlpos : 0 < left S a := by
    have := a.hu
    unfold left
    positivity
  apply mul_left_cancel₀ hlpos.ne'
  linear_combination (4*(e.w:ℤ)^2-(e.d:ℤ)^2)*hj' -
    ((e.w:ℤ)^2*(4*(f.w:ℤ)^2-(f.d:ℤ)^2))*hi

theorem regular_bound (h : Move a b e) (he : regular S K a b e) :
    (e.x:ℤ) ≤ (e.d:ℤ)^2 * |norm S K a| ∨
    (e.x:ℤ) ≤ 4*(e.g:ℤ)^2 * |norm S K b| := by
  obtain ⟨j,hj⟩ := step_identity h S K
  have h0 : j ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hj
    exact he (sub_eq_zero.mp hj)
  have hle := abs_sub (4*(e.g:ℤ)^2 * norm S K b) ((e.d:ℤ)^2 * norm S K a)
  rw [hj,abs_mul (2*(e.x:ℤ)+e.d), abs_of_nonneg (by positivity : (0:ℤ) ≤ 2*e.x+e.d),
    abs_mul (4*(e.g:ℤ)^2),abs_of_nonneg (by positivity : (0:ℤ) ≤ 4*(e.g:ℤ)^2),
    abs_mul ((e.d:ℤ)^2),abs_of_nonneg (sq_nonneg (e.d:ℤ))] at hle
  have h1 := mul_le_mul_of_nonneg_left (Int.one_le_abs h0)
    (by positivity : (0:ℤ) ≤ 2*e.x+e.d)
  omega

end Ordowski224.Scales
