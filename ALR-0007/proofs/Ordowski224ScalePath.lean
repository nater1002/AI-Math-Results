import Ordowski224ScaleWalk

set_option autoImplicit false

namespace Ordowski224.Scales

def Point.prod (a b : Point) : Point :=
  ⟨a.u*b.u, a.v*b.v, mul_pos a.hu b.hu, mul_pos a.hv b.hv⟩

def one : Point := ⟨1,1,by decide,by decide⟩

/-- Sorted scale paths are closed under interleaving. -/
inductive Path (N : ℕ) : ℚ → Point → Point → ℕ → Prop
  | nil (t : ℚ) (a : Point) : Path N t a a 0
  | cons {t : ℚ} {a b z : Point} {n : ℕ} (e : Atom) (hm : Move a b e)
      (hs : t ≤ e.scale) (hn : e.scale ≤ N) (p : Path N e.scale b z n) :
      Path N t a z (n+1)

variable {N m n : ℕ} {a b c d : Point} {t : ℚ} {e : Atom}

theorem Move.rprod (h : Move a b e) (c : Point) :
    Move (a.prod c) (b.prod c) e := by
  simp only [Point.prod,Move]
  constructor
  · rw [mul_right_comm _ c.u, h.1, mul_right_comm _ c.u]
  · rw [mul_right_comm _ c.v, h.2, mul_right_comm _ c.v]

theorem Move.lprod (h : Move a b e) (c : Point) :
    Move (c.prod a) (c.prod b) e := by
  simp only [Point.prod,Move]
  constructor
  · rw [mul_assoc,h.1,mul_assoc]
  · rw [mul_assoc,h.2,mul_assoc]

theorem Path.rprod (p : Path N t a b m) (c : Point) :
    Path N t (a.prod c) (b.prod c) m := by
  induction p with
  | nil => exact .nil _ _
  | cons e hm hs hn _ ih => exact .cons e (hm.rprod c) hs hn ih

theorem Path.lprod (p : Path N t a b m) (c : Point) :
    Path N t (c.prod a) (c.prod b) m := by
  induction p with
  | nil => exact .nil _ _
  | cons e hm hs hn _ ih => exact .cons e (hm.lprod c) hs hn ih

theorem Path.merge (p : Path N t a b m) (q : Path N t c d n) :
    Path N t (a.prod c) (b.prod d) (m+n) := by
  generalize hk : m+n = k
  induction k using Nat.strong_induction_on generalizing t a b c d m n with
  | ind k ih =>
    cases p with
    | nil =>
      rw [←hk,Nat.zero_add]
      exact q.lprod _
    | @cons _ _ i _ m e he hs hu p =>
      cases q with
      | nil =>
        rw [←hk,Nat.add_zero]
        exact (Path.cons e he hs hu p).rprod _
      | @cons _ _ j _ n f hf ht hv q =>
        rcases le_total e.scale f.scale with h|h
        · rw [show k = m+(n+1)+1 by omega]
          apply Path.cons e (he.rprod _) hs hu
          exact ih _ (by omega) p (Path.cons f hf h hv q) rfl
        · rw [show k = (m+1)+n+1 by omega]
          apply Path.cons f (hf.lprod _) ht hv
          exact ih _ (by omega) (Path.cons e he h hu p) q rfl

end Ordowski224.Scales
