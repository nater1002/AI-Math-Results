import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A minimax bound for matching whole output cuts by whole input rows
The nonnegative matrix is completely arbitrary (its entries may be valuation times log prime).
A cut chooses one bit **per column**, shared by all its rows. A reconstruction chooses
one bit per row. The distance is the sum of the absolute column-mass discrepancies, so the
theorem does not assume rowwise independent errors or pairwise disjoint supports.
No asymptotic statement or external number-theoretic assumption is used.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace OutputCutMinimax
variable {I Q : Type*} [Fintype I] [Fintype Q]

/-- Mass of one side of a fixed global cut in one row. -/
def side (w : Q → ℝ) (c : Q → Bool) (b : Bool) : ℝ :=
  ∑ q, if c q = b then w q else 0

private theorem sides (w : Q → ℝ) (c : Q → Bool) :
    side w c true + side w c false = ∑ q, w q := by
  unfold side
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  cases c q <;> simp

/-- True column mass of the selected rows minus the entire selected output column. -/
def distance (w : I → Q → ℝ) (c : Q → Bool) (s : I → Bool) : ℝ :=
  ∑ q, |(∑ i, if s i = true then w i q else 0) -
         (if c q = true then ∑ i, w i q else 0)|

private theorem column (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Bool) (s : I → Bool) :
    |(∑ i, if s i = true then w i else 0) - (if b = true then ∑ i, w i else 0)|
    = ∑ i, if b = !(s i) then w i else 0 := by
  have hn (v : Bool) : 0 ≤ side w s v :=
    Finset.sum_nonneg (fun i _ => by
      change 0 ≤ (if s i = v then w i else 0)
      split <;> simp [hw])
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, sub_zero]
    change |side w s true| = _
    rw [abs_of_nonneg (hn true)]
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> simp
  | true =>
    simp only [ite_true]
    change |side w s true - ∑ i, w i| = _
    rw [← sides w s]
    have e : side w s true - (side w s true + side w s false) = -side w s false := by ring
    rw [e, abs_neg, abs_of_nonneg (hn false)]
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> simp

/-- There is no cancellation among selected/missed masses at a single column. -/
theorem distance_eq_sum (w : I → Q → ℝ) (hw : ∀ i q, 0 ≤ w i q)
    (c : Q → Bool) (s : I → Bool) :
    distance w c s = ∑ i, side (w i) c (!(s i)) := by
  unfold distance
  calc
    _ = ∑ q, ∑ i, if c q = !(s i) then w i q else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      exact column (fun i => w i q) (fun i => hw i q) (c q) s
    _ = _ := Finset.sum_comm

def bestRow (w : Q → ℝ) (c : Q → Bool) : ℝ := min (side w c true) (side w c false)

/-- Minimum over all actual row selections (including the empty selection). -/
def best (w : I → Q → ℝ) (c : Q → Bool) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (distance w c)

theorem best_eq (w : I → Q → ℝ) (hw : ∀ i q, 0 ≤ w i q) (c : Q → Bool) :
    best w c = ∑ i, bestRow (w i) c := by
  classical
  let s : I → Bool := fun i => if side (w i) c true ≤ side (w i) c false then false else true
  have eqv (i : I) : side (w i) c (!(s i)) = bestRow (w i) c := by
    by_cases h : side (w i) c true ≤ side (w i) c false
    · simp [s, h, bestRow]
    · simp [s, h, bestRow, min_eq_right (le_of_not_ge h)]
  have lb (i : I) (b : Bool) : bestRow (w i) c ≤ side (w i) c (!b) := by
    cases b <;> simp [bestRow]
  apply le_antisymm
  · calc
      best w c ≤ distance w c s := Finset.inf'_le _ (Finset.mem_univ s)
      _ = _ := by rw [distance_eq_sum w hw]; exact Finset.sum_congr rfl (fun i _ => eqv i)
  · apply Finset.le_inf'
    intro t _
    rw [distance_eq_sum w hw]
    exact Finset.sum_le_sum (fun i _ => lb i (t i))

private def sign (b : Bool) : ℝ := if b = true then 1 else -1
private theorem sign_not (b : Bool) : sign (!b) = - sign b := by cases b <;> simp [sign]
private theorem sign_self (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

private def flip [DecidableEq Q] (a : Q) : (Q → Bool) ≃ (Q → Bool) where
  toFun c j := if j = a then !(c j) else c j
  invFun c j := if j = a then !(c j) else c j
  left_inv c := by funext j; by_cases h : j = a <;> simp [h]
  right_inv c := by funext j; by_cases h : j = a <;> simp [h]

private theorem cross (q t : Q) :
    (𝔼 c : Q → Bool, sign (c q) * sign (c t)) = if q = t then 1 else 0 := by
  classical
  by_cases h : q = t
  · subst t
    simpa only [eq_self, ite_true, sign_self] using (Fintype.expect_const (ι := Q → Bool) (1 : ℝ))
  · rw [ite_eq_right h]
    have he := Fintype.expect_equiv (flip q)
      (fun c : Q → Bool => sign (c q) * sign (c t))
      (fun c : Q → Bool => -(sign (c q) * sign (c t))) (by
        intro c
        simp [flip, Ne.symm h, sign_not])
    rw [Finset.expect_neg_distrib] at he
    linarith

private def deviation (w : Q → ℝ) (c : Q → Bool) := ∑ q, w q * sign (c q)

private theorem second_moment (w : Q → ℝ) :
    (𝔼 c : Q → Bool, deviation w c ^ 2) = ∑ q, w q ^ 2 := by
  classical
  have expand (c : Q → Bool) :
      deviation w c ^ 2 = ∑ q, ∑ t, (w q * w t) * (sign (c q) * sign (c t)) := by
    simp only [deviation, sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp_rw [expand, Finset.expect_sum_comm, ← Finset.mul_expect, cross]
  apply Finset.sum_congr rfl
  intro q _
  simp [mul_ite, sq]

private theorem diff (w : Q → ℝ) (c : Q → Bool) :
    deviation w c = side w c true - side w c false := by
  unfold deviation side
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  cases c q <;> simp [sign]

private theorem two_best (w : Q → ℝ) (c : Q → Bool) :
    2 * bestRow w c = (∑ q, w q) - |deviation w c| := by
  rw [diff, ← sides w c]
  unfold bestRow
  rcases le_total (side w c true) (side w c false) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Sum outside the heaviest column in a row. -/
def deficit [Nonempty Q] (w : Q → ℝ) : ℝ :=
  (∑ q, w q) - Finset.univ.sup' Finset.univ_nonempty w

private theorem upperRow [Nonempty Q] (w : Q → ℝ) (hw : ∀ q, 0 ≤ w q) (c : Q → Bool) :
    bestRow w c ≤ deficit w := by
  classical
  unfold deficit
  apply le_sub_iff_add_le.mpr
  rw [add_comm, ← le_sub_iff_add_le]
  apply Finset.sup'_le
  intro q _
  have h : w q ≤ side w c (c q) := by
    calc
      w q = (if c q = c q then w q else 0) := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun j => if c j = c q then w j else 0)
        (fun j _ => by split <;> simp [hw]) (Finset.mem_univ q)
  have e := sides w c
  rcases hq : c q with _ | _
  · rw [hq] at h
    have hb : bestRow w c ≤ side w c true := min_le_left _ _
    linarith
  · rw [hq] at h
    have hb : bestRow w c ≤ side w c false := min_le_right _ _
    linarith

private theorem lowerRow [Nonempty Q] (w : Q → ℝ) (hw : ∀ q, 0 ≤ w q) :
    deficit w / 4 ≤ 𝔼 c : Q → Bool, bestRow w c := by
  classical
  let W := ∑ q, w q
  let M := Finset.univ.sup' Finset.univ_nonempty w
  have hW : 0 ≤ W := Finset.sum_nonneg (fun q _ => hw q)
  have hm (q : Q) : w q ≤ M := Finset.le_sup' w (Finset.mem_univ q)
  have hM : 0 ≤ M := (hw (Classical.choice ‹Nonempty Q›)).trans (hm _)
  have sum_sq_le : (∑ q, w q ^ 2) ≤ W * M := by
    dsimp [W]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun q _ => by simpa [sq] using mul_le_mul_of_nonneg_left (hm q) (hw q))
  have cs := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Q → Bool))
    (fun c => |deviation w c|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sq_abs, Finset.expect_const Finset.univ_nonempty, second_moment] at cs
  have hb : (𝔼 c : Q → Bool, |deviation w c|) ≤ (W + M)/2 := by
    by_contra! h
    have hx : 0 ≤ (W+M)/2 := by linarith
    have hx' := mul_self_lt_mul_self hx h
    nlinarith [sq_nonneg (W-M)]
  have e : 2 * (𝔼 c : Q → Bool, bestRow w c) =
      W - (𝔼 c : Q → Bool, |deviation w c|) := by
    rw [Finset.mul_expect]
    simp_rw [two_best]
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
  change (W-M)/4 ≤ _
  linarith

/-- The optimum over whole output cuts of the best available whole-row match. -/
def worst (w : I → Q → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (best w)

/-- Two-sided uniform finite matching threshold. Both extrema run over all Boolean choices.
In particular the witness for the lower bound is a single column cut for **every** row selection.
No hypotheses about actual signed cuts, exact divisibility, or prime distribution occur. -/
theorem outputCutMinimax [Nonempty Q]
    (w : I → Q → ℝ) (hw : ∀ i q, 0 ≤ w i q) :
    (∑ i, deficit (w i)) / 4 ≤ worst w ∧ worst w ≤ ∑ i, deficit (w i) := by
  classical
  constructor
  · calc
      (∑ i, deficit (w i)) / 4 = ∑ i, deficit (w i) / 4 := by simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ ∑ i, 𝔼 c : Q → Bool, bestRow (w i) c := Finset.sum_le_sum (fun i _ => lowerRow (w i) (hw i))
      _ = 𝔼 c : Q → Bool, ∑ i, bestRow (w i) c := (Finset.expect_sum_comm ..).symm
      _ = 𝔼 c : Q → Bool, best w c := by simp_rw [best_eq w hw]
      _ ≤ worst w := Finset.expect_le Finset.univ_nonempty (fun c hc => Finset.le_sup' (best w) hc)
  · apply Finset.sup'_le
    intro c _
    rw [best_eq w hw]
    exact Finset.sum_le_sum (fun i _ => upperRow (w i) (hw i) c)
end OutputCutMinimax
#print axioms OutputCutMinimax.distance_eq_sum
#print axioms OutputCutMinimax.best_eq
#print axioms OutputCutMinimax.outputCutMinimax

namespace OutputCutMinimax
namespace Natural
open Finset
open scoped BigOperators Classical

variable {I : Type*} [Fintype I]

/-- The output primes of a positive integer. -/
abbrev Col (A : ℕ) := {p : ℕ // p ∈ A.primeFactors}

def product (x : I → ℕ) : ℕ := ∏ i, x i

/-- A reconstruction chooses whole input rows (not arbitrary pieces of them). -/
def rows (x : I → ℕ) (s : I → Bool) : ℕ := ∏ i, if s i = true then x i else 1

private def ext (A : ℕ) (c : Col A → Bool) (p : ℕ) : Bool :=
  if h : p ∈ A.primeFactors then c ⟨p,h⟩ else false

private def powers (A : ℕ) (c : Col A → Bool) : ℕ →₀ ℕ :=
  A.factorization.filter (fun p => ext A c p = true)

/-- Product of the **full** prime powers selected by one cut. -/
def output (A : ℕ) (c : Col A → Bool) : ℕ := (powers A c).prod (fun p e => p ^ e)

private theorem powers_le (A : ℕ) (c : Col A → Bool) : powers A c ≤ A.factorization := by
  intro p
  simp only [powers, Finsupp.filter_apply]
  split <;> simp

theorem output_dvd (A : ℕ) (c : Col A → Bool) : output A c ∣ A :=
  Nat.prod_pow_dvd_of_le_factorization (powers_le A c)

/-- This column parameter genuinely selects either all occurrences of the prime or none. -/
theorem output_exponent (A : ℕ) (c : Col A → Bool) (p : Col A) :
    (output A c).factorization p.val = if c p = true then A.factorization p.val else 0 := by
  unfold output
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (powers_le A c)]
  change (if ext A c p.val = true then A.factorization p.val else 0) = _
  have h : ext A c p.val = c p := by
    unfold ext
    split
    · rfl
    · rename_i h'; exact False.elim (h' p.property)
  rw [h]

private theorem row_dvd (x : I → ℕ) (s : I → Bool) : rows x s ∣ product x := by
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  split <;> simp

private theorem input_dvd (x : I → ℕ) (i : I) : x i ∣ product x :=
  Finset.dvd_prod_of_mem x (Finset.mem_univ i)

private theorem ptotal (x : I → ℕ) (hx : ∀ i, x i ≠ 0) : product x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)

private theorem exponent_rows (x : I → ℕ) (hx : ∀ i, x i ≠ 0) (s : I → Bool) (p : ℕ) :
    (rows x s).factorization p = ∑ i, if s i = true then (x i).factorization p else 0 := by
  unfold rows
  rw [Nat.factorization_prod (fun i _ => by split <;> simp [hx]), Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> simp

private theorem exponent_total (x : I → ℕ) (hx : ∀ i, x i ≠ 0) (p : ℕ) :
    (product x).factorization p = ∑ i, (x i).factorization p := by
  unfold product
  rw [Nat.factorization_prod (fun i _ => hx i), Finset.sum_apply']

def mass (n p : ℕ) : ℝ := (n.factorization p : ℝ) * Real.log (p : ℝ)

private theorem log_on {A n : ℕ} (hA : A ≠ 0) (h : n ∣ A) :
    Real.log (n : ℝ) = ∑ q : Col A, mass n q.val := by
  rw [Real.log_nat_eq_sum_factorization, Finset.sum_coe_sort]
  exact n.factorization.sum_of_support_subset (Nat.primeFactors_mono h hA)
    (fun p e => (e : ℝ) * Real.log (p : ℝ)) (by simp)

private theorem logp_nonneg {A : ℕ} (p : Col A) : 0 ≤ Real.log (p.val : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors p.property).one_le)

private theorem mass_nonneg {A : ℕ} (n : ℕ) (p : Col A) : 0 ≤ mass n p.val :=
  mul_nonneg (Nat.cast_nonneg _) (logp_nonneg p)

/-- The sum of the logarithms of the numerator and denominator after cancelling the gcd. -/
def ell (r u : ℕ) : ℝ :=
  Real.log ((r / Nat.gcd r u : ℕ) : ℝ) + Real.log ((u / Nat.gcd r u : ℕ) : ℝ)

private theorem ell_exponents {A r u : ℕ} (hA : A ≠ 0) (hr : r ∣ A) (hu : u ∣ A) :
    ell r u = ∑ q : Col A, |mass r q.val - mass u q.val| := by
  have hr0 : r ≠ 0 := (Nat.pos_of_dvd_of_pos hr (Nat.pos_of_ne_zero hA)).ne'
  have hu0 : u ≠ 0 := (Nat.pos_of_dvd_of_pos hu (Nat.pos_of_ne_zero hA)).ne'
  unfold ell
  rw [log_on hA ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left r u)).trans hr),
      log_on hA ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r u)).trans hu), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [mass, Nat.factorization_div (Nat.gcd_dvd_left r u),
    Nat.factorization_div (Nat.gcd_dvd_right r u), Nat.factorization_gcd hr0 hu0,
    Finsupp.tsub_apply, Finsupp.inf_apply]
  change (((r.factorization q.val - min _ _ : ℕ) : ℝ) * _ +
    ((u.factorization q.val - min _ _ : ℕ) : ℝ) * _) = _
  rcases le_total (r.factorization q.val) (u.factorization q.val) with h | h
  · have hh : (r.factorization q.val : ℝ) * Real.log (q.val : ℝ) ≤
             (u.factorization q.val : ℝ) * Real.log (q.val : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (logp_nonneg q)
    rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr hh), Nat.cast_sub h]
    simp; ring
  · have hh : (u.factorization q.val : ℝ) * Real.log (q.val : ℝ) ≤
             (r.factorization q.val : ℝ) * Real.log (q.val : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (logp_nonneg q)
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr hh), Nat.cast_sub h]
    simp; ring

/-- All bits in a column determine one cut shared by all rows. There is no hypothesis on the
overlap of the prime supports of the input numbers. -/
theorem ell_eq_distance (x : I → ℕ) (hx : ∀ i, x i ≠ 0)
    (c : Col (product x) → Bool) (s : I → Bool) :
    ell (rows x s) (output (product x) c) =
      distance (fun i (q : Col (product x)) => mass (x i) q.val) c s := by
  rw [ell_exponents (ptotal x hx) (row_dvd x s) (output_dvd _ c)]
  unfold distance
  apply Finset.sum_congr rfl
  intro q _
  congr 2
  · unfold mass
    rw [exponent_rows x hx, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> simp
  · unfold mass
    rw [output_exponent]
    cases c q <;> simp [exponent_total x hx, Finset.sum_mul]

private theorem hasPrime {n : ℕ} (h : 2 ≤ n) : n.primeFactors.Nonempty := by
  have hn := (Nat.two_le_iff n).mp h
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn.2
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.1⟩⟩

/-- Row deficit calculated from the row integer alone, maximizing only over its own primes. -/
def rowGap (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  Real.log (n : ℝ) - n.primeFactors.sup' (hasPrime hn) (mass n)

private theorem rowGap_eq {A n : ℕ} [Nonempty (Col A)] (hn : 2 ≤ n) (hA : A ≠ 0)
    (hd : n ∣ A) : rowGap n hn = deficit (fun p : Col A => mass n p.val) := by
  unfold rowGap deficit
  rw [log_on hA hd]
  congr 1
  apply le_antisymm
  · apply Finset.sup'_le
    intro p hp
    let p' : Col A := ⟨p, Nat.primeFactors_mono hd hA hp⟩
    exact Finset.le_sup' (fun t : Col A => mass n t.val) (Finset.mem_univ p')
  · apply Finset.sup'_le
    intro p _
    by_cases h : p.val ∈ n.primeFactors
    · exact Finset.le_sup' (mass n) h
    · have hz : n.factorization p.val = 0 := Finsupp.notMem_support_iff.mp h
      have hp : 0 ≤ n.primeFactors.sup' (hasPrime hn) (mass n) := by
        obtain ⟨t,ht⟩ := hasPrime hn
        exact (mass_nonneg n (⟨t,ht⟩ : Col n)).trans (Finset.le_sup' (mass n) ht)
      simpa [mass, hz] using hp

/-- The complete finite natural-number minimax claim (note §1).
For all finite nonempty families of actual integers `x i ≥ 2`, with all full prime-power cuts
of their product and all whole-row selections, compare the worst optimal *reduced* rational
height with the total logarithmic row deficits; no bound on rank, multiplicities or overlap.
The cut giving the lower bound is not asserted to be a prescribed sign cut of any candidate. -/
theorem actualOutputCutMinimax [Nonempty I] (x : I → ℕ) (hx : ∀ i, 2 ≤ x i) :
    let J := ∑ i, rowGap (x i) (hx i)
    let D := Finset.univ.sup' Finset.univ_nonempty (fun c : Col (product x) → Bool =>
      Finset.univ.inf' Finset.univ_nonempty (fun s : I → Bool =>
        ell (rows x s) (output (product x) c)))
    J / 4 ≤ D ∧ D ≤ J := by
  classical
  have hx0 (i : I) : x i ≠ 0 := ((Nat.two_le_iff _).mp (hx i)).1
  have ha := ptotal x hx0
  have h2 : 2 ≤ product x := by
    let i := Classical.choice ‹Nonempty I›
    exact (hx i).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (input_dvd x i))
  obtain ⟨p,hp⟩ := hasPrime h2
  let _ : Nonempty (Col (product x)) := ⟨⟨p,hp⟩⟩
  let w : I → Col (product x) → ℝ := fun i q => mass (x i) q.val
  have hj : ∑ i, rowGap (x i) (hx i) = ∑ i, deficit (w i) :=
    Finset.sum_congr rfl (fun i _ => rowGap_eq (hx i) ha (input_dvd x i))
  have hd : (Finset.univ.sup' Finset.univ_nonempty (fun c : Col (product x) → Bool =>
      Finset.univ.inf' Finset.univ_nonempty (fun s : I → Bool =>
        ell (rows x s) (output (product x) c)))) = worst w := by
    unfold worst best
    apply Finset.sup'_congr
    · ext c; simp
    · intro c _
      apply Finset.inf'_congr
      · ext s; simp
      · intro s _
        exact ell_eq_distance x hx0 c s
  dsimp only
  rw [hj, hd]
  exact outputCutMinimax w (fun i q => mass_nonneg (x i) q)

end Natural
end OutputCutMinimax
#print axioms OutputCutMinimax.Natural.output_exponent
#print axioms OutputCutMinimax.Natural.ell_eq_distance
#print axioms OutputCutMinimax.Natural.actualOutputCutMinimax
