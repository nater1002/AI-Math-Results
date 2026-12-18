import Ordowski224ScaleBounds

set_option autoImplicit false

namespace Ordowski224.Scales

/-- A path where all the a priori local budgets have already been proved. -/
inductive Walk (S K : ℕ) (L : ℚ) : Point → Point → ℕ → Prop
  | nil (a : Point) : Walk S K L a a 0
  | cons {a b z : Point} {n : ℕ} (i : Step S K L a b) (w : Walk S K L b z n) :
      Walk S K L a z (n+1)

private def Rate (L : ℚ) (a z : Point) (n : ℕ) : Prop :=
  ∃ h : ℕ, weight L z ≤ weight L a ^ h ∧ h^2 * 7 ≤ 9 * 7^n

variable {a b c d z : Point} {n : ℕ} {S K : ℕ} {L : ℚ}

private theorem rate_nil (L : ℚ) (a : Point) : Rate L a a 0 :=
  ⟨1, by simp, by decide⟩

private theorem rate_pair (i : Step S K L a b) (j : Step S K L b c)
    (hr : regular S K a b i.e) (tail : Rate L c z n) : Rate L a z (n+2) := by
  obtain ⟨h,hw,hh⟩ := tail
  have hc := weight_one i.base c
  have hbound : weight L c ≤ weight L a ^ 7 := by
    apply le_trans _ (i.seven j hr)
    nlinarith [j.e.cone]
  refine ⟨7*h, hw.trans ?_, ?_⟩
  · rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hbound h
  · rw [pow_add]
    nlinarith only [hh]

private theorem rate_triple (i : Step S K L a b) (j : Step S K L b c)
    (k : Step S K L c d) (hi : regular S K a b i.e) (hj : regular S K b c j.e)
    (tail : Rate L d z n) : Rate L a z (n+3) := by
  obtain ⟨h,hw,hh⟩ := tail
  have hd := weight_one i.base d
  have hbound : weight L d ≤ weight L a ^ 18 := by
    apply le_trans _ (i.eighteen j k hi hj)
    nlinarith [k.e.cone]
  refine ⟨18*h, hw.trans ?_, ?_⟩
  · rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hbound h
  · rw [pow_add]
    nlinarith only [hh, sq_nonneg h]

private theorem regular_run (hS : 0 < S) (i : Step S K L a b) (hi : regular S K a b i.e)
    (w : Walk S K L b z n) : Rate L a z (n+1) := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    cases w with
    | nil => exact ⟨3,i.single_plain,by decide⟩
    | @cons _ c _ n j tail =>
      cases tail with
      | nil => exact rate_pair i j hi (rate_nil _ _)
      | @cons _ d _ m k rest =>
        by_cases hk : regular S K c d k.e
        · exact rate_pair i j hi (ih m (by omega) k hk rest)
        · have hj : regular S K b c j.e := by
            by_contra hn
            exact hk (next_regular hS j.move k.move hn)
          apply rate_triple i j k hi hj
          cases rest with
          | nil => exact rate_nil _ _
          | @cons _ _ _ m' l after =>
            exact ih m' (by omega) l (next_regular hS k.move l.move hk) after

theorem walk_growth (hS : 0 < S) (w : Walk S K L a z n) :
    ∃ h : ℕ, weight L z ≤ weight L a ^ h ∧ h^2 ≤ 2 * 7^n := by
  cases w with
  | nil => exact ⟨1,by simp,by decide⟩
  | @cons _ b _ n i tail =>
    by_cases hi : regular S K a b i.e
    · obtain ⟨h,hw,hh⟩ := regular_run hS i hi tail
      exact ⟨h,hw,by omega⟩
    · have htail : Rate L b z n := by
        cases tail with
        | nil => exact rate_nil _ _
        | cons j after => exact regular_run hS j (next_regular hS i.move j.move hi) after
      obtain ⟨h,hw,hh⟩ := htail
      have hb := weight_one i.base b
      refine ⟨3*h,hw.trans ?_,?_⟩
      · rw [pow_mul]
        exact pow_le_pow_left₀ (by linarith) i.single_plain h
      · rw [pow_succ 7 n]
        nlinarith only [hh, sq_nonneg h]

theorem walk_height (hS : 0 < S) (hL : 1 ≤ L) (w : Walk S K L a z n) :
    weight L z ≤ weight L a ^ (2 * 7^((n+1)/2)) := by
  obtain ⟨h,hw,he⟩ := walk_growth hS w
  apply hw.trans
  apply pow_le_pow_right₀ (weight_one hL a)
  apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
  rw [mul_pow,←pow_mul]
  have hg : 7^n ≤ (7:ℕ)^((n+1)/2*2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms walk_height

end Ordowski224.Scales
