import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
/-!
Adapted from Left to Solve / open-math-agents PR #140271, head 086c7588160c2566e23f4694d17bdbed6b32bced, author claude, 2026-11-30.
Apache License 2.0; see references/lefttosolve-apache-2.0.txt.
Modifications: namespace isolate; narrowed imports; split mathematical proof from compressed data and certificate checks.
-/
namespace Ordowski224.R3ExtOne
/-- Exactly one exponent exceeds 1, reduced cleared equation. -/
def OneRepeated : Prop := ∀ p q r e f g k : ℕ, p.Prime → q.Prime → r.Prime →
  3 ≤ p → p < q → q < r → p < 8192 → 0 < e → 0 < f → 0 < g →
  (1 < e ∨ 1 < f ∨ 1 < g) → (f=1 ∧ g=1 ∨ e=1 ∧ g=1 ∨ e=1 ∧ f=1) →
  25 < k → k < 214 → ¬IsSquare k →
  let D := 8*(p+1)*(q+1)*(r+1)
  let C := (p*p^e+(if Even e then p+2 else 2*p+1)) *
    (q*q^f+(if Even f then q+2 else 2*q+1)) * (r*r^g+(if Even g then r+2 else 2*r+1))
  D^2*((p^e*q^f*r^g)^2-1) ≠ k*C*(C-D)

/-! Three distinct odd primes, exactly one of them with exponent at least two
(the exponent is unbounded). The normalised equation `64*(N^2-1) = k*L*(L-8)` is
excluded by a certificate tree over boxes of `(p, q, r, E)`: interval bounds on `k`
from monotone factor bounds, residue bans via Euler's criterion, composite gaps,
and exact checks. The tree is stored Huffman-coded in hexadecimal literals, cut into
pieces that are checked one theorem at a time; the decoder is untrusted and only
`check` is proved sound. -/


namespace A224Leaf

/-! ## Arithmetic of one prime-power factor -/

def cc (x e : ℕ) : ℕ := if e % 2 = 0 then x+2 else 2*x+1

def CC (x e : ℕ) : ℕ := x*x^e + cc x e

def cnt (x e : ℕ) : ℕ := CC x e / (x+1)

lemma cc_eq (x e : ℕ) : (if Even e then x+2 else 2*x+1) = cc x e := by
  unfold cc
  by_cases h : e % 2 = 0
  · simp [h, Nat.even_iff]
  · simp [h, Nat.even_iff]

lemma dvd_CC (x e : ℕ) : (x+1) ∣ CC x e := by
  have h : ((x:ℤ) - (-1)) ∣ (x:ℤ)^(e+1) - (-1)^(e+1) := sub_dvd_pow_sub_pow _ _ _
  rw [sub_neg_eq_add] at h
  rcases Nat.even_or_odd e with he | he
  · have hc : cc x e = x + 2 := by simp [cc, Nat.even_iff.mp he]
    have hp : ((-1:ℤ))^(e+1) = -1 := (he.add_one).neg_one_pow
    rw [hp] at h
    have : ((x+1 : ℕ) : ℤ) ∣ ((CC x e : ℕ) : ℤ) := by
      have hx : ((CC x e : ℕ) : ℤ) = ((x:ℤ)^(e+1) - (-1)) + ((x:ℤ)+1) := by
        simp only [CC, hc]; push_cast; ring
      rw [hx]; push_cast
      exact dvd_add h (dvd_refl _)
    exact Int.natCast_dvd_natCast.mp this
  · have hc : cc x e = 2*x + 1 := by simp [cc, Nat.odd_iff.mp he]
    have hp : ((-1:ℤ))^(e+1) = 1 := (he.add_one).neg_one_pow
    rw [hp] at h
    have : ((x+1 : ℕ) : ℤ) ∣ ((CC x e : ℕ) : ℤ) := by
      have hx : ((CC x e : ℕ) : ℤ) = ((x:ℤ)^(e+1) - 1) + 2*((x:ℤ)+1) := by
        simp only [CC, hc]; push_cast; ring
      rw [hx]; push_cast
      exact dvd_add h (dvd_mul_left _ _)
    exact Int.natCast_dvd_natCast.mp this

lemma cnt_mul (x e : ℕ) : (x+1) * cnt x e = CC x e := Nat.mul_div_cancel' (dvd_CC x e)

lemma cnt_one (x : ℕ) : cnt x 1 = x + 1 := by
  have h := cnt_mul x 1
  have : CC x 1 = (x+1)*(x+1) := by simp [CC, cc]; ring
  rw [this] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

lemma cc_le (x e : ℕ) (hx : 1 ≤ x) : cc x e ≤ 2*x+1 := by unfold cc; split <;> omega

lemma cc_ge (x e : ℕ) : x+2 ≤ cc x e ∨ x = 0 := by unfold cc; split <;> omega

/-- The factor decreases with the exponent: `CC x (e+1) ≤ x * CC x e`. -/
lemma CC_succ_le (x e : ℕ) (hx : 2 ≤ x) : CC x (e+1) ≤ x * CC x e := by
  have h1 : cc x (e+1) ≤ x * cc x e := by
    unfold cc
    split <;> split <;> nlinarith
  unfold CC
  have : x * x ^ (e+1) = x * (x * x^e) := by ring
  nlinarith

/-- `cnt x e / x^e` is antitone in `e`, cross-multiplied. -/
lemma ratio_step (x : ℕ) (hx : 2 ≤ x) (e : ℕ) : cnt x (e+1) ≤ x * cnt x e := by
  have hs := CC_succ_le x e hx
  rw [← cnt_mul, ← cnt_mul] at hs
  have hs2 : (x+1) * cnt x (e+1) ≤ (x+1) * (x * cnt x e) := by
    calc (x+1) * cnt x (e+1) ≤ x * ((x+1) * cnt x e) := hs
      _ = (x+1) * (x * cnt x e) := by ring
  exact Nat.le_of_mul_le_mul_left hs2 (by omega)

lemma ratio_anti_add (x : ℕ) (hx : 2 ≤ x) (e : ℕ) : ∀ d : ℕ,
    cnt x (e+d) * x^e ≤ cnt x e * x^(e+d)
  | 0 => by simp
  | d+1 => by
    have ih := ratio_anti_add x hx e d
    have hs := ratio_step x hx (e+d)
    calc cnt x (e + (d+1)) * x^e = cnt x (e+d+1) * x^e := by ring_nf
      _ ≤ (x * cnt x (e+d)) * x^e := Nat.mul_le_mul_right _ hs
      _ = x * (cnt x (e+d) * x^e) := by ring
      _ ≤ x * (cnt x e * x^(e+d)) := Nat.mul_le_mul_left _ ih
      _ = cnt x e * x^(e + (d+1)) := by ring

/-- `cnt x e / x^e` is antitone in `e`, cross-multiplied. -/
lemma ratio_anti (x : ℕ) (hx : 2 ≤ x) (e f : ℕ) (hef : e ≤ f) :
    cnt x f * x^e ≤ cnt x e * x^f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hef
  exact ratio_anti_add x hx e d

/- ## Bands, boxes and the per-factor bounds -/

/-- `hi = 0` means unbounded. -/
def InB (x a b : ℕ) : Prop := a ≤ x ∧ (b = 0 ∨ x ≤ b)

structure St where
  a0 : ℕ
  b0 : ℕ
  a1 : ℕ
  b1 : ℕ
  a2 : ℕ
  b2 : ℕ
  big : ℕ
  e0 : ℕ
  e1 : ℕ

def lo1 (_a b : ℕ) : ℕ × ℕ := if b = 0 then (1,1) else (b+1, b)
def hi1 (a : ℕ) : ℕ × ℕ := (a+1, a)
def loBig (a b e1 : ℕ) : ℕ × ℕ := if a = b ∧ e1 ≠ 0 then (cnt a e1, a^e1) else (a, a+1)
def hiBig (a b e0 : ℕ) : ℕ × ℕ :=
  if a = b then (cnt a e0, a^e0)
  else if b = 0 then (a^e0 + 2, a^e0) else (b*a^e0 + 2*(b+1), (b+1)*a^e0)

/-- Lower and upper bounds `n/d` for `cnt / mass`, cross-multiplied. -/
def FB (lo hi : ℕ × ℕ) (c m : ℕ) : Prop := lo.1 * m ≤ lo.2 * c ∧ hi.2 * c ≤ hi.1 * m

lemma fb_one {x a b : ℕ} (h : InB x a b) : FB (lo1 a b) (hi1 a) (x+1) x := by
  obtain ⟨ha, hb⟩ := h
  unfold FB lo1 hi1
  constructor
  · split <;> simp_all; nlinarith
  · simp; nlinarith

lemma fb_big {x a b e0 e1 E : ℕ} (h : InB x a b) (ha : 2 ≤ a) (he : InB E e0 e1) (_he0 : 1 ≤ e0) :
    FB (loBig a b e1) (hiBig a b e0) (cnt x E) (x^E) := by
  obtain ⟨hax, hxb⟩ := h
  obtain ⟨heE, hEe⟩ := he
  have hx : 2 ≤ x := le_trans ha hax
  have hmul := cnt_mul x E
  have hcc := cc_le x E (by omega)
  have hCCge : x * x^E ≤ CC x E := by unfold CC; omega
  have hCCle : CC x E ≤ x * x^E + (2*x+1) := by unfold CC; omega
  constructor
  · unfold loBig
    split
    next hs =>
      obtain ⟨hab, he1⟩ := hs
      have hxa : x = a := by rcases hxb with h | h <;> omega
      subst hxa
      rcases hEe with h | h
      · exact absurd h he1
      · simpa [mul_comm] using ratio_anti x hx E e1 h
    next =>
      -- a * x^E ≤ (a+1) * cnt x E
      have : a * x^E * (x+1) ≤ (a+1) * cnt x E * (x+1) := by
        have h2 : (a+1) * cnt x E * (x+1) = (a+1) * CC x E := by rw [← hmul]; ring
        rw [h2]
        have h3 : a * x^E * (x+1) ≤ (a+1) * (x * x^E) := by nlinarith [Nat.zero_le (x^E)]
        exact h3.trans (Nat.mul_le_mul_left _ hCCge)
      exact Nat.le_of_mul_le_mul_right this (by omega)
  · unfold hiBig
    split
    next hab =>
      have hxa : x = a := by rcases hxb with h | h <;> omega
      subst hxa
      simpa [mul_comm] using ratio_anti x hx e0 E heE
    next hab =>
      have hX : a^e0 ≤ x^E :=
        le_trans (Nat.pow_le_pow_left hax e0) (Nat.pow_le_pow_right (by omega) heE)
      have hα : 1 ≤ a^e0 := Nat.one_le_pow _ _ (by omega)
      split
      next hb0 =>
        -- a^e0 * cnt ≤ (a^e0 + 2) * x^E
        have : a^e0 * cnt x E * (x+1) ≤ (a^e0 + 2) * x^E * (x+1) := by
          have h2 : a^e0 * cnt x E * (x+1) = a^e0 * CC x E := by rw [← hmul]; ring
          rw [h2]
          calc a^e0 * CC x E ≤ a^e0 * (x * x^E + (2*x+1)) := Nat.mul_le_mul_left _ hCCle
            _ ≤ (a^e0 + 2) * x^E * (x+1) := by nlinarith
        exact Nat.le_of_mul_le_mul_right this (by omega)
      next hb0 =>
        have hxb' : x ≤ b := by rcases hxb with h | h <;> omega
        have : (b+1)*a^e0 * cnt x E * (x+1) ≤ (b*a^e0 + 2*(b+1)) * x^E * (x+1) := by
          have h2 : (b+1)*a^e0 * cnt x E * (x+1) = (b+1)*a^e0 * CC x E := by rw [← hmul]; ring
          rw [h2]
          calc (b+1)*a^e0 * CC x E ≤ (b+1)*a^e0 * (x * x^E + (2*x+1)) := Nat.mul_le_mul_left _ hCCle
            _ ≤ (b*a^e0 + 2*(b+1)) * x^E * (x+1) := by
              obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hxb'
              obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hX
              rw [ht, hs]
              have key : ((x+t)*a^e0 + 2*(x+t+1)) * (a^e0+s) * (x+1) =
                  (x+t+1)*a^e0 * (x * (a^e0+s) + (2*x+1)) +
                  (a^e0*(a^e0+s)*t + (x+t+1)*(a^e0 + 2*s*x + 2*s)) := by ring
              rw [key]; exact Nat.le_add_right _ _
        exact Nat.le_of_mul_le_mul_right this (by omega)

lemma fb_mul {l1 h1 l2 h2 : ℕ × ℕ} {c1 m1 c2 m2 : ℕ} (f1 : FB l1 h1 c1 m1) (f2 : FB l2 h2 c2 m2) :
    FB (l1.1*l2.1, l1.2*l2.2) (h1.1*h2.1, h1.2*h2.2) (c1*c2) (m1*m2) := by
  obtain ⟨a1, b1⟩ := f1
  obtain ⟨a2, b2⟩ := f2
  constructor
  · calc l1.1*l2.1*(m1*m2) = (l1.1*m1)*(l2.1*m2) := by ring
      _ ≤ (l1.2*c1)*(l2.2*c2) := Nat.mul_le_mul a1 a2
      _ = _ := by ring
  · calc h1.2*h2.2*(c1*c2) = (h1.2*c1)*(h2.2*c2) := by ring
      _ ≤ (h1.1*m1)*(h2.1*m2) := Nat.mul_le_mul b1 b2
      _ = _ := by ring


/- ## The interval test -/

def sqList : List ℕ := [36,49,64,81,100,121,144,169,196]

lemma sq_of_mem {k : ℕ} (h : k ∈ sqList) : IsSquare k := by
  simp only [sqList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨10, rfl⟩
  · exact ⟨11, rfl⟩
  · exact ⟨12, rfl⟩
  · exact ⟨13, rfl⟩
  · exact ⟨14, rfl⟩

def ivOK (nL dL nH dH n0 : ℕ) (bans : List ℕ) : Bool :=
  decide (8*dL < nL*n0) &&
  (let lower := max (64*dH*dH/(nH*nH) + 1) 26
   let upper := min (64*dL*dL*n0/(nL*(nL*n0 - 8*dL))) 213
   (List.range' lower (upper + 1 - lower)).all (fun k => sqList.contains k || bans.contains k))

lemma ivOK_sound {nL dL nH dH n0 N L k : ℕ} {bans : List ℕ}
    (hlo : nL*N ≤ dL*L) (hhi : dH*L ≤ nH*N) (hn0 : n0 ≤ N) (hN : 1 < N)
    (hk : 25 < k) (hk2 : k < 214) (hs : ¬IsSquare k) (hban : k ∉ bans)
    (heq : 64*(N^2-1) = k*L*(L-8)) : ivOK nL dL nH dH n0 bans = false := by
  have hN2 : 1 < N^2 := Nat.one_lt_pow (by decide) hN
  have hL : 8 < L := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, mul_zero] at heq
    omega
  have hstrict : 64*N^2 < k*L^2 := calc
    64*N^2 = k*L*(L-8)+64 := by omega
    _ < k*L*(L-8)+k*L*8 := by
      have := Nat.mul_le_mul (show 26 ≤ k by omega) (show 9 ≤ L by omega)
      omega
    _ = k*L^2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 8 ≤ L)]
      ring
  unfold ivOK
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpos, hall⟩ := h
  have hnL : 0 < nL := by
    rcases Nat.eq_zero_or_pos nL with h0 | h0
    · rw [h0] at hpos; simp at hpos
    · exact h0
  -- lower bound
  have hklo : 64*dH*dH/(nH*nH) < k := by
    rcases Nat.eq_zero_or_pos nH with hnH | hnH
    · rw [hnH]; simp; omega
    rcases Nat.eq_zero_or_pos dH with hdH | hdH
    · rw [hdH]; simp; omega
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hnH hnH)).mpr
    apply Nat.lt_of_mul_lt_mul_right (a := N^2)
    calc 64*dH*dH*N^2 = (64*N^2)*(dH*dH) := by ring
      _ < (k*L^2)*(dH*dH) := Nat.mul_lt_mul_of_pos_right hstrict (Nat.mul_pos hdH hdH)
      _ = k*((dH*L)*(dH*L)) := by ring
      _ ≤ k*((nH*N)*(nH*N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hhi hhi)
      _ = k*(nH*nH)*N^2 := by ring
  -- upper bound
  have hsub : (nL*n0 - 8*dL)*N ≤ (nL*N - 8*dL)*n0 := by
    rw [Nat.sub_mul, Nat.sub_mul]
    have h1 : nL*n0*N = nL*N*n0 := by ring
    rw [h1]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hn0) _
  have hA : k*(nL*N)*(nL*N - 8*dL) ≤ 64*dL*dL*N^2 := by
    have h1 : k*(nL*N)*(nL*N - 8*dL) ≤ k*(dL*L)*(dL*L - 8*dL) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) (Nat.sub_le_sub_right hlo _)
    have h2 : k*(dL*L)*(dL*L - 8*dL) = dL*dL*(k*L*(L-8)) := by
      rw [show dL*L - 8*dL = dL*(L-8) by rw [Nat.mul_sub, mul_comm dL 8]]; ring
    rw [h2, ← heq] at h1
    calc k*(nL*N)*(nL*N - 8*dL) ≤ dL*dL*(64*(N^2-1)) := h1
      _ ≤ dL*dL*(64*N^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = 64*dL*dL*N^2 := by ring
  have hB : k*(nL*(nL*n0 - 8*dL)) ≤ 64*dL*dL*n0 := by
    refine Nat.le_of_mul_le_mul_right (c := N*N) ?_ (Nat.mul_pos (by omega) (by omega))
    calc k*(nL*(nL*n0 - 8*dL))*(N*N) = k*nL*N*((nL*n0 - 8*dL)*N) := by ring
      _ ≤ k*nL*N*((nL*N - 8*dL)*n0) := Nat.mul_le_mul_left _ hsub
      _ = (k*(nL*N)*(nL*N - 8*dL))*n0 := by ring
      _ ≤ (64*dL*dL*N^2)*n0 := Nat.mul_le_mul_right _ hA
      _ = 64*dL*dL*n0*(N*N) := by ring
  have hden : 0 < nL*(nL*n0 - 8*dL) := Nat.mul_pos hnL (by omega)
  have hkhi : k ≤ 64*dL*dL*n0/(nL*(nL*n0 - 8*dL)) := (Nat.le_div_iff_mul_le hden).mpr hB
  have hmem : k ∈ List.range' (max (64*dH*dH/(nH*nH) + 1) 26)
      (min (64*dL*dL*n0/(nL*(nL*n0 - 8*dL))) 213 + 1 - max (64*dH*dH/(nH*nH) + 1) 26) := by
    have ha : max (64*dH*dH/(nH*nH) + 1) 26 ≤ k := max_le (by omega) (by omega)
    have hb : k ≤ min (64*dL*dL*n0/(nL*(nL*n0 - 8*dL))) 213 := le_min hkhi (by omega)
    rw [List.mem_range'_1]
    constructor
    · exact ha
    · omega
  have := List.all_eq_true.mp hall k hmem
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with h | h
  · exact hs (sq_of_mem h)
  · exact hban h


/- ## Residue bans via Euler's criterion -/

def pmF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f+1, b, e, m =>
    if e = 0 then 1 % m
    else (if e % 2 = 1 then b % m else 1 % m) * pmF f (b*b % m) (e/2) m % m

lemma lt_two_pow_succ (n : ℕ) : n < 2^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

lemma pmF_eq (m : ℕ) : ∀ f b e : ℕ, e < 2^f → pmF f b e m = b^e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this; simp [pmF]
  | succ f ih =>
    intro b e he
    by_cases h0 : e = 0
    · subst h0; simp [pmF]
    · have hlt : e/2 < 2^f := by rw [pow_succ] at he; omega
      simp only [pmF, h0, ite_false]
      rw [ih _ _ hlt]
      have he2 := Nat.div_add_mod e 2
      have hb : b^e = (if e % 2 = 1 then b else 1) * (b*b)^(e/2) := by
        rcases Nat.mod_two_eq_zero_or_one e with h | h
        · rw [ite_eq_right (by omega), one_mul, ← pow_two, ← pow_mul]
          congr 1; omega
        · rw [ite_eq_left h, ← pow_two, ← pow_mul, ← pow_succ']
          congr 1; omega
      rw [hb, Nat.mul_mod, ← Nat.pow_mod]
      by_cases hp : e % 2 = 1
      · simp [hp]
      · simp [hp]

def noRes (x k : ℕ) : Bool := pmF ((x-1)/2+1) (k*(k-4)) ((x-1)/2) x == x - 1

lemma noRes_sound {x k L N : ℕ} (hx : x.Prime) (hx3 : 3 ≤ x) (hdvd : x ∣ N) (hk : 25 < k)
    (hL : 8 < L) (hN : 1 ≤ N) (heq : 64*(N^2-1) = k*L*(L-8)) : noRes x k = false := by
  have := Fact.mk hx
  have hodd : x % 2 = 1 := Nat.odd_iff.mp (hx.odd_of_ne_two (by omega))
  set m := (x-1)/2 with hm
  have h2m : 2*m = x - 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hsum : k*L*(L-8) + 64 = 64*N^2 := by
    have : 1 ≤ N^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hz : ((N : ℕ) : ZMod x) = 0 := (ZMod.natCast_eq_zero_iff N x).mpr hdvd
  set K : ZMod x := (k : ZMod x) with hK
  set T : ZMod x := (L : ZMod x) with hT
  have hrel : K*T*(T-8) + 64 = 0 := by
    have := congrArg (fun n : ℕ => (n : ZMod x)) hsum
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hz] at this
    rw [Nat.cast_sub (by omega : 8 ≤ L)] at this
    simpa [hK, hT] using this
  have hne2 : (2 : ZMod x) ≠ 0 := by
    intro h
    have : x ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 x).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide) this
    omega
  have hne1 : (-1 : ZMod x) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hne11 : (-1 : ZMod x) ≠ 1 := by
    intro h
    apply hne2
    have : (2 : ZMod x) = 1 - (-1) := by ring
    rw [this, h, sub_self]
  have key : (K*(K-4))^m = 0 ∨ (K*(K-4))^m = 1 := by
    by_cases hK0 : K = 0
    · left
      rw [hK0, zero_mul]; exact zero_pow (by omega)
    · set u := K*T - 4*K
      have hu : u^2 = 16*(K*(K-4)) := by
        have : u^2 = K*(K*T*(T-8)) + 16*K^2 := by ring
        rw [this, show K*T*(T-8) = -64 by linear_combination hrel]; ring
      have h16 : (16 : ZMod x)^m = 1 := by
        have h4 : (4 : ZMod x) ≠ 0 := by
          intro h
          have : (4 : ZMod x) = 2*2 := by norm_num
          rw [this] at h
          exact hne2 (mul_self_eq_zero.mp h)
        rw [show (16 : ZMod x) = 4^2 by norm_num, ← pow_mul, h2m]
        exact ZMod.pow_card_sub_one_eq_one h4
      have hpow : (16 : ZMod x)^m * (K*(K-4))^m = u^(x-1) := by
        rw [← mul_pow, ← hu, ← pow_mul, h2m]
      rw [h16, one_mul] at hpow
      rw [hpow]
      by_cases hu0 : u = 0
      · left; rw [hu0]; exact zero_pow (by omega)
      · right; exact ZMod.pow_card_sub_one_eq_one hu0
  unfold noRes
  rw [pmF_eq x _ _ _ (lt_two_pow_succ _)]
  apply Bool.eq_false_iff.mpr
  intro h
  have h' : (k*(k-4))^m % x = x - 1 := by simpa using h
  have hc := congrArg (fun n : ℕ => (n : ZMod x)) h'
  simp only [ZMod.natCast_mod] at hc
  rw [Nat.cast_sub (by omega : 1 ≤ x), ZMod.natCast_self, zero_sub] at hc
  push_cast [Nat.cast_sub (by omega : 4 ≤ k)] at hc
  rw [← hK] at hc
  rcases key with hk0 | hk1
  · exact hne1 (hc.symm.trans hk0)
  · exact hne11 (hc.symm.trans hk1)

/- ## Composite gaps -/

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

def fastComp (t : ℕ) : Bool := smallPrimes.any (fun d => t % d == 0 && d < t)

def compRange : ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | t, n+1, ws =>
    if fastComp t then compRange (t+1) n ws
    else match ws with
      | [] => false
      | w :: ws' => (t % w == 0 && 1 < w && w < t) && compRange (t+1) n ws'

lemma not_prime_of_dvd {t d : ℕ} (h1 : 1 < d) (h2 : d < t) (h3 : t % d = 0) : ¬ t.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

lemma fastComp_sound {t : ℕ} (h : fastComp t = true) : ¬ t.Prime := by
  unfold fastComp at h
  obtain ⟨d, hd, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have : 2 ≤ d := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  exact not_prime_of_dvd (by omega) hc.2 hc.1

lemma compRange_sound : ∀ (n t : ℕ) (ws : List ℕ), compRange t n ws = true →
    ∀ x, t ≤ x → x < t + n → ¬ x.Prime
  | 0, t, ws, _, x, h1, h2 => by omega
  | n+1, t, ws, h, x, h1, h2 => by
    unfold compRange at h
    split at h
    next hf =>
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact fastComp_sound hf
      · exact compRange_sound n (t+1) ws h x hlt (by omega)
    next hf =>
      match ws, h with
      | [], h => simp at h
      | w :: ws', h =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hm, hw1⟩, hw2⟩, hr⟩ := h
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · exact not_prime_of_dvd hw1 hw2 hm
        · exact compRange_sound n (t+1) ws' hr x hlt (by omega)


/- ## States and the checker -/

def bA (st : St) (i : ℕ) : ℕ := if i = 0 then st.a0 else if i = 1 then st.a1 else st.a2
def bB (st : St) (i : ℕ) : ℕ := if i = 0 then st.b0 else if i = 1 then st.b1 else st.b2
def setB (st : St) (i a b : ℕ) : St :=
  if i = 0 then {st with a0 := a, b0 := b}
  else if i = 1 then {st with a1 := a, b1 := b} else {st with a2 := a, b2 := b}

def ex (big E i : ℕ) : ℕ := if i = big then E else 1

def val (x0 x1 x2 i : ℕ) : ℕ := if i = 0 then x0 else if i = 1 then x1 else x2

def NN (big E x0 x1 x2 : ℕ) : ℕ := x0^(ex big E 0) * x1^(ex big E 1) * x2^(ex big E 2)
def LL (big E x0 x1 x2 : ℕ) : ℕ := cnt x0 (ex big E 0) * cnt x1 (ex big E 1) * cnt x2 (ex big E 2)

def Holds (st : St) (x0 x1 x2 E : ℕ) : Prop :=
  InB x0 st.a0 st.b0 ∧ InB x1 st.a1 st.b1 ∧ InB x2 st.a2 st.b2 ∧ InB E st.e0 st.e1

def fLo (st : St) (i : ℕ) : ℕ × ℕ :=
  if i = st.big then loBig (bA st i) (bB st i) st.e1 else lo1 (bA st i) (bB st i)
def fHi (st : St) (i : ℕ) : ℕ × ℕ :=
  if i = st.big then hiBig (bA st i) (bB st i) st.e0 else hi1 (bA st i)
def m0 (st : St) (i : ℕ) : ℕ := if i = st.big then (bA st i)^st.e0 else bA st i

def ivLeaf (st : St) (bans : List ℕ) : Bool :=
  decide (2 ≤ st.a0 ∧ 2 ≤ st.a1 ∧ 2 ≤ st.a2 ∧ 1 ≤ st.e0) &&
  ivOK ((fLo st 0).1*(fLo st 1).1*(fLo st 2).1) ((fLo st 0).2*(fLo st 1).2*(fLo st 2).2)
    ((fHi st 0).1*(fHi st 1).1*(fHi st 2).1) ((fHi st 0).2*(fHi st 1).2*(fHi st 2).2)
    (m0 st 0 * m0 st 1 * m0 st 2) bans

def exLeaf (st : St) : Bool :=
  st.a0 == st.b0 && st.a1 == st.b1 && st.a2 == st.b2 && st.b0 != 0 && st.b1 != 0 && st.b2 != 0 &&
  st.e0 == st.e1 && st.e1 != 0 &&
  (let N := NN st.big st.e0 st.a0 st.a1 st.a2
   let L := LL st.big st.e0 st.a0 st.a1 st.a2
   64*(N^2-1) % (L*(L-8)) != 0)

def skipLeaf (st : St) : Bool :=
  (st.b0 != 0 && st.b0 < st.a0) || (st.b1 != 0 && st.b1 < st.a1) || (st.b2 != 0 && st.b2 < st.a2) ||
  (st.b1 != 0 && st.b1 ≤ st.a0) || (st.b2 != 0 && st.b2 ≤ st.a1) || (st.e1 != 0 && st.e1 < st.e0)

inductive Cert where
  | iv : Cert
  | ex : Cert
  | sk : Cert
  | sp (i m : ℕ) (l r : Cert) : Cert
  | se (m : ℕ) (l r : Cert) : Cert
  | ban (i : ℕ) (ks : List ℕ) (c : Cert) : Cert
  | shr (i : ℕ) (ws : List ℕ) (c : Cert) : Cert
  | ref (j : ℕ) : Cert

def stBeq (s t : St) : Bool :=
  s.a0 == t.a0 && s.b0 == t.b0 && s.a1 == t.a1 && s.b1 == t.b1 && s.a2 == t.a2 && s.b2 == t.b2 &&
  s.big == t.big && s.e0 == t.e0 && s.e1 == t.e1

def refOK : ℕ → St → List ℕ → List (St × List ℕ) → Bool
  | _, _, _, [] => false
  | 0, st, bans, (s, bs) :: _ => stBeq s st && bs == bans
  | j+1, st, bans, _ :: rest => refOK j st bans rest

def check : Cert → St → List ℕ → List (St × List ℕ) → Bool
  | .iv, st, bans, _ => ivLeaf st bans
  | .ex, st, _, _ => exLeaf st
  | .sk, st, _, _ => skipLeaf st
  | .sp i m l r, st, bans, kn =>
      check l (setB st i (bA st i) m) bans kn && check r (setB st i (m+1) (bB st i)) bans kn
  | .se m l r, st, bans, kn =>
      check l {st with e1 := m} bans kn && check r {st with e0 := m+1} bans kn
  | .ban i ks c, st, bans, kn =>
      (bA st i == bB st i && bB st i != 0 && decide (3 ≤ bA st i) && ks.all (noRes (bA st i))) &&
        check c st (ks ++ bans) kn
  | .shr i ws c, st, bans, kn =>
      (bB st i != 0 && compRange (bA st i + 1) (bB st i - bA st i) ws) &&
        check c (setB st i (bA st i) (bA st i)) bans kn
  | .ref j, st, bans, kn => refOK j st bans kn

/- ## Soundness -/

structure Ctx (st : St) (x0 x1 x2 E k : ℕ) (bans : List ℕ) : Prop where
  p0 : x0.Prime
  p1 : x1.Prime
  p2 : x2.Prime
  h3 : 3 ≤ x0
  h01 : x0 < x1
  h12 : x1 < x2
  hold : Holds st x0 x1 x2 E
  hE : 1 ≤ E
  hbig : st.big < 3
  hk : 25 < k
  hk2 : k < 214
  hs : ¬ IsSquare k
  hban : k ∉ bans
  heq : 64*((NN st.big E x0 x1 x2)^2-1) = k*(LL st.big E x0 x1 x2)*((LL st.big E x0 x1 x2)-8)

lemma inB_val {st : St} {x0 x1 x2 E : ℕ} (h : Holds st x0 x1 x2 E) (i : ℕ) :
    InB (val x0 x1 x2 i) (bA st i) (bB st i) := by
  obtain ⟨h0, h1, h2, _⟩ := h
  unfold val bA bB
  split <;> [exact h0; (split <;> [exact h1; exact h2])]

lemma holds_setB {st : St} {x0 x1 x2 E : ℕ} (h : Holds st x0 x1 x2 E) (i a b : ℕ)
    (hi : InB (val x0 x1 x2 i) a b) : Holds (setB st i a b) x0 x1 x2 E := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold setB
  unfold val at hi
  by_cases i0 : i = 0
  · simp only [i0, ite_true] at hi ⊢; exact ⟨hi, h1, h2, h3⟩
  · by_cases i1 : i = 1
    · simp only [i1, ite_true] at hi ⊢; exact ⟨h0, hi, h2, h3⟩
    · simp only [i0, i1, ite_false] at hi ⊢; exact ⟨h0, h1, hi, h3⟩

lemma big_setB (st : St) (i a b : ℕ) : (setB st i a b).big = st.big := by
  unfold setB; split <;> [rfl; (split <;> rfl)]

lemma N_pos_gt {big E x0 x1 x2 : ℕ} (h0 : 3 ≤ x0) (h1 : 3 ≤ x1) (h2 : 3 ≤ x2) (hE : 1 ≤ E) :
    1 < NN big E x0 x1 x2 := by
  unfold NN
  have e : ∀ i, 1 ≤ ex big E i := fun i => by unfold ex; split <;> omega
  have a := Nat.pow_le_pow_left h0 (ex big E 0)
  have b := Nat.pow_le_pow_left h1 (ex big E 1)
  have c := Nat.pow_le_pow_left h2 (ex big E 2)
  have a' : 3 ≤ 3^(ex big E 0) := by
    calc 3 = 3^1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (e 0)
  have : 3 ≤ x0^(ex big E 0) := le_trans a' a
  have hb : 1 ≤ x1^(ex big E 1) := Nat.one_le_pow _ _ (by omega)
  have hc : 1 ≤ x2^(ex big E 2) := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul (Nat.mul_le_mul this hb) hc
  omega

lemma L_gt {big E x0 x1 x2 k : ℕ} (hN : 1 < NN big E x0 x1 x2)
    (heq : 64*((NN big E x0 x1 x2)^2-1) = k*(LL big E x0 x1 x2)*((LL big E x0 x1 x2)-8)) :
    8 < LL big E x0 x1 x2 := by
  have hN2 : 1 < (NN big E x0 x1 x2)^2 := Nat.one_lt_pow (by decide) hN
  by_contra! h
  rw [Nat.sub_eq_zero_of_le h, mul_zero] at heq
  omega

lemma dvd_N {big E x0 x1 x2 : ℕ} (i : ℕ) (hi : i < 3) (hE : 1 ≤ E) :
    val x0 x1 x2 i ∣ NN big E x0 x1 x2 := by
  have e : 1 ≤ ex big E i := by unfold ex; split <;> omega
  unfold NN
  interval_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
  · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _


lemma fb_pos {st : St} {x0 x1 x2 E : ℕ} (h : Holds st x0 x1 x2 E) (i : ℕ)
    (ha : 2 ≤ bA st i) (he0 : 1 ≤ st.e0) :
    FB (fLo st i) (fHi st i) (cnt (val x0 x1 x2 i) (ex st.big E i)) ((val x0 x1 x2 i)^(ex st.big E i)) ∧
    m0 st i ≤ (val x0 x1 x2 i)^(ex st.big E i) := by
  have hv := inB_val h i
  have hE : InB E st.e0 st.e1 := h.2.2.2
  unfold fLo fHi m0 ex
  by_cases hb : i = st.big
  · simp only [hb, ite_true]
    rw [hb] at hv ha
    refine ⟨fb_big hv ha hE he0, ?_⟩
    exact le_trans (Nat.pow_le_pow_left hv.1 _) (Nat.pow_le_pow_right (by have := hv.1; omega) hE.1)
  · simp only [hb, ite_false, pow_one, cnt_one]
    exact ⟨fb_one hv, hv.1⟩

lemma ivLeaf_sound {st : St} {bans : List ℕ} {x0 x1 x2 E k : ℕ} (hc : ivLeaf st bans = true)
    (ctx : Ctx st x0 x1 x2 E k bans) : False := by
  unfold ivLeaf at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h0, h1, h2, he⟩, hiv⟩ := hc
  obtain ⟨f0, n0⟩ := fb_pos ctx.hold 0 (by simpa [bA] using h0) he
  obtain ⟨f1, n1⟩ := fb_pos ctx.hold 1 (by simpa [bA] using h1) he
  obtain ⟨f2, n2⟩ := fb_pos ctx.hold 2 (by simpa [bA] using h2) he
  have F := fb_mul (fb_mul f0 f1) f2
  simp only [val] at F n0 n1 n2
  simp only [ite_true, show (1:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide, ite_false] at F n0 n1 n2
  have hN := N_pos_gt (big := st.big) (E := E) (x0 := x0) (x1 := x1) (x2 := x2) ctx.h3 (by have := ctx.h3; have := ctx.h01; omega)
    (by have := ctx.h3; have := ctx.h01; have := ctx.h12; omega) ctx.hE
  have := ivOK_sound (N := NN st.big E x0 x1 x2) (L := LL st.big E x0 x1 x2) (bans := bans)
    (n0 := m0 st 0 * m0 st 1 * m0 st 2) F.1 F.2 (Nat.mul_le_mul (Nat.mul_le_mul n0 n1) n2) hN
    ctx.hk ctx.hk2 ctx.hs ctx.hban ctx.heq
  rw [hiv] at this
  contradiction

lemma exLeaf_sound {st : St} {bans : List ℕ} {x0 x1 x2 E k : ℕ} (hc : exLeaf st = true)
    (ctx : Ctx st x0 x1 x2 E k bans) : False := by
  unfold exLeaf at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, z0⟩, z1⟩, z2⟩, ee⟩, ez⟩, hmod⟩ := hc
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨aE, bE⟩⟩ := ctx.hold
  have hx0 : x0 = st.a0 := by rcases b0 with h | h <;> omega
  have hx1 : x1 = st.a1 := by rcases b1 with h | h <;> omega
  have hx2 : x2 = st.a2 := by rcases b2 with h | h <;> omega
  have hEE : E = st.e0 := by rcases bE with h | h <;> omega
  have heq := ctx.heq
  rw [hx0, hx1, hx2, hEE] at heq
  rw [heq, mul_assoc] at hmod
  exact hmod (Nat.mul_mod_left _ _)

lemma skipLeaf_sound {st : St} {bans : List ℕ} {x0 x1 x2 E k : ℕ} (hc : skipLeaf st = true)
    (ctx : Ctx st x0 x1 x2 E k bans) : False := by
  unfold skipLeaf at hc
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨aE, bE⟩⟩ := ctx.hold
  have := ctx.h01; have := ctx.h12
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
  rcases hc with (((((⟨h1,h2⟩|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩) <;> omega

def Valid (st : St) (bans : List ℕ) : Prop := ∀ x0 x1 x2 E k : ℕ, Ctx st x0 x1 x2 E k bans → False

def AllValid : List (St × List ℕ) → Prop
  | [] => True
  | x :: r => Valid x.1 x.2 ∧ AllValid r

lemma stBeq_eq {s t : St} (h : stBeq s t = true) : s = t := by
  cases s; cases t
  simp only [stBeq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  rfl

lemma refOK_sound : ∀ (j : ℕ) (st : St) (bans : List ℕ) (kn : List (St × List ℕ)),
    refOK j st bans kn = true → AllValid kn → Valid st bans
  | _, _, _, [], h, _ => by simp [refOK] at h
  | 0, st, bans, (s, bs) :: _, h, hv => by
    simp only [refOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← stBeq_eq h1, ← h2]
    exact hv.1
  | j+1, st, bans, _ :: rest, h, hv => refOK_sound j st bans rest h hv.2

theorem sound (kn : List (St × List ℕ)) (hkn : AllValid kn) : ∀ (c : Cert) (st : St) (bans : List ℕ)
    (x0 x1 x2 E k : ℕ), check c st bans kn = true → Ctx st x0 x1 x2 E k bans → False
  | .ref j, st, bans, x0, x1, x2, E, k, hc, ctx => refOK_sound j st bans kn hc hkn x0 x1 x2 E k ctx
  | .iv, st, bans, x0, x1, x2, E, k, hc, ctx => ivLeaf_sound hc ctx
  | .ex, st, bans, x0, x1, x2, E, k, hc, ctx => exLeaf_sound hc ctx
  | .sk, st, bans, x0, x1, x2, E, k, hc, ctx => skipLeaf_sound hc ctx
  | .sp i m l r, st, bans, x0, x1, x2, E, k, hc, ctx => by
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨hl, hr⟩ := hc
    have hv := inB_val ctx.hold i
    by_cases hm : val x0 x1 x2 i ≤ m
    · refine sound kn hkn l _ bans x0 x1 x2 E k hl ?_
      have hh := holds_setB ctx.hold i (bA st i) m ⟨hv.1, Or.inr hm⟩
      exact { ctx with hold := hh, hbig := by rw [big_setB]; exact ctx.hbig,
                       heq := by rw [big_setB]; exact ctx.heq }
    · refine sound kn hkn r _ bans x0 x1 x2 E k hr ?_
      have hh := holds_setB ctx.hold i (m+1) (bB st i) ⟨by omega, hv.2⟩
      exact { ctx with hold := hh, hbig := by rw [big_setB]; exact ctx.hbig,
                       heq := by rw [big_setB]; exact ctx.heq }
  | .se m l r, st, bans, x0, x1, x2, E, k, hc, ctx => by
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨hl, hr⟩ := hc
    obtain ⟨h0, h1, h2, ⟨hE0, hE1⟩⟩ := ctx.hold
    by_cases hm : E ≤ m
    · exact sound kn hkn l _ bans x0 x1 x2 E k hl
        { ctx with hold := ⟨h0, h1, h2, ⟨hE0, Or.inr hm⟩⟩ }
    · exact sound kn hkn r _ bans x0 x1 x2 E k hr
        { ctx with hold := ⟨h0, h1, h2, ⟨show m + 1 ≤ E by omega, hE1⟩⟩ }
  | .ban i ks c, st, bans, x0, x1, x2, E, k, hc, ctx => by
    simp only [check, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hab, hb0⟩, h3⟩, hall⟩, hsub⟩ := hc
    have hv := inB_val ctx.hold i
    have hv1 := hv.1
    have hxv : val x0 x1 x2 i = bA st i := by rcases hv.2 with h | h <;> omega
    have hi3 : i < 3 ∨ 3 ≤ i := by omega
    have hprime : (val x0 x1 x2 i).Prime := by
      unfold val; split <;> [exact ctx.p0; (split <;> [exact ctx.p1; exact ctx.p2])]
    have hdvd : val x0 x1 x2 i ∣ NN st.big E x0 x1 x2 := by
      rcases hi3 with h | h
      · exact dvd_N i h ctx.hE
      · have hi0 : i ≠ 0 := by omega
        have hi1 : i ≠ 1 := by omega
        have : val x0 x1 x2 i = val x0 x1 x2 2 := by simp [val, hi0, hi1]
        rw [this]; exact dvd_N 2 (by decide) ctx.hE
    have hN := N_pos_gt (big := st.big) (E := E) (x0 := x0) (x1 := x1) (x2 := x2) ctx.h3 (by have := ctx.h3; have := ctx.h01; omega)
      (by have := ctx.h3; have := ctx.h01; have := ctx.h12; omega) ctx.hE
    have hL := L_gt hN ctx.heq
    have hnk : k ∉ ks := by
      intro hk
      have h1 := List.all_eq_true.mp hall k hk
      rw [← hxv, noRes_sound hprime (by rw [hxv]; exact h3) hdvd ctx.hk hL (by omega) ctx.heq] at h1
      contradiction
    exact sound kn hkn c st (ks ++ bans) x0 x1 x2 E k hsub
      { ctx with hban := by simp only [List.mem_append, not_or]; exact ⟨hnk, ctx.hban⟩ }
  | .shr i ws c, st, bans, x0, x1, x2, E, k, hc, ctx => by
    simp only [check, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨hb0, hcomp⟩, hsub⟩ := hc
    have hv := inB_val ctx.hold i
    have hprime : (val x0 x1 x2 i).Prime := by
      unfold val; split <;> [exact ctx.p0; (split <;> [exact ctx.p1; exact ctx.p2])]
    have hv1 := hv.1
    have hle : val x0 x1 x2 i ≤ bB st i := by rcases hv.2 with h | h <;> omega
    have hx : val x0 x1 x2 i = bA st i := by
      by_contra hne
      exact compRange_sound _ _ ws hcomp (val x0 x1 x2 i) (by omega) (by omega) hprime
    refine sound kn hkn c _ bans x0 x1 x2 E k hsub ?_
    have hh := holds_setB ctx.hold i (bA st i) (bA st i) ⟨by omega, Or.inr (by omega)⟩
    exact { ctx with hold := hh, hbig := by rw [big_setB]; exact ctx.hbig,
                     heq := by rw [big_setB]; exact ctx.heq }


/- ## Compact certificate encoding (untrusted: only `check` matters) -/

structure Bits where
  cur : ℕ
  rest : List ℕ

def rdBit (b : Bits) : ℕ × Bits :=
  if b.cur ≤ 1 then
    match b.rest with
    | [] => (0, ⟨0, []⟩)
    | c :: cs => (c % 2, ⟨c / 2, cs⟩)
  else (b.cur % 2, ⟨b.cur / 2, b.rest⟩)

inductive HT where
  | lf (s : ℕ) : HT
  | nd (z o : HT) : HT

def rdSym : HT → Bits → ℕ × Bits
  | .lf s, b => (s, b)
  | .nd z o, b =>
    let r := rdBit b
    if r.1 = 0 then rdSym z r.2 else rdSym o r.2

def rdFix : ℕ → Bits → ℕ × Bits
  | 0, b => (0, b)
  | n+1, b =>
    let r := rdBit b
    let s := rdFix n r.2
    (r.1 + 2*s.1, s.2)

def rdGam (b : Bits) : ℕ × Bits :=
  let r := rdFix 5 b
  rdFix r.1 r.2

def rdList (rd : Bits → ℕ × Bits) : ℕ → Bits → List ℕ × Bits
  | 0, b => ([], b)
  | n+1, b =>
    let r := rd b
    let s := rdList rd n r.2
    (r.1 :: s.1, s.2)

def dflt (a b : ℕ) : ℕ := if b = 0 then max (2*a) (a+1) else (a+b)/2

def unzig (base d : ℕ) : ℕ := if d % 2 = 0 then base + d/2 else base - (d+1)/2

def dec (tT dT bT wT : HT) : ℕ → St → Bits → Option (Cert × Bits)
  | 0, _, _ => none
  | fuel+1, st, b =>
    let r := rdSym tT b
    let t := r.1
    let b1 := r.2
    if t = 0 then some (.iv, b1)
    else if t = 1 then some (.ex, b1)
    else if t = 2 then some (.sk, b1)
    else if t ≤ 5 then
      let i := t - 3
      let rd := rdSym dT b1
      let m := unzig (dflt (bA st i) (bB st i)) rd.1
      match dec tT dT bT wT fuel (setB st i (bA st i) m) rd.2 with
      | none => none
      | some (l, b3) =>
        match dec tT dT bT wT fuel (setB st i (m+1) (bB st i)) b3 with
        | none => none
        | some (rr, b4) => some (.sp i m l rr, b4)
    else if t = 6 then
      let m := if st.e1 = 0 then st.e0 else (st.e0 + st.e1)/2
      match dec tT dT bT wT fuel {st with e1 := m} b1 with
      | none => none
      | some (l, b3) =>
        match dec tT dT bT wT fuel {st with e0 := m+1} b3 with
        | none => none
        | some (rr, b4) => some (.se m l rr, b4)
    else if t ≤ 9 then
      let i := t - 7
      let rn := rdSym bT b1
      let rk := rdList (rdFix 8) rn.1 rn.2
      match dec tT dT bT wT fuel st rk.2 with
      | none => none
      | some (c, b4) => some (.ban i (rk.1.map (· + 26)) c, b4)
    else if t = 13 then
      let rj := rdGam b1
      some (.ref rj.1, rj.2)
    else
      let i := t - 10
      let rn := rdSym wT b1
      let rw := rdList rdGam rn.1 rn.2
      match dec tT dT bT wT fuel (setB st i (bA st i) (bA st i)) rw.2 with
      | none => none
      | some (c, b4) => some (.shr i rw.1 c, b4)

def rdBig (b : Bits) : ℕ × Bits :=
  let r := rdFix 7 b
  rdFix r.1 r.2

def rdHdr (b : Bits) : (St × List ℕ) × Bits :=
  let r0 := rdBig b
  let r1 := rdBig r0.2
  let r2 := rdBig r1.2
  let r3 := rdBig r2.2
  let r4 := rdBig r3.2
  let r5 := rdBig r4.2
  let r6 := rdBig r5.2
  let r7 := rdBig r6.2
  let r8 := rdBig r7.2
  let rn := rdBig r8.2
  let rk := rdList (rdFix 8) rn.1 rn.2
  ((⟨r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1⟩, rk.1.map (· + 26)), rk.2)


#print axioms sound
end A224Leaf
end Ordowski224.R3ExtOne
