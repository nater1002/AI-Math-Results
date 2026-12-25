import Ordowski224AlignedDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq

/-!
R3 normalization to the actual finite-set square count.
Adapted from @justusklocke-cloud, Left to Solve PR #29923 (commit
20bdb459c9781b4a62bce8828e720b97e550ec7) and PR #222128 (large-base
cutoff), Apache-2.0; see references/lefttosolve-apache-2.0.txt.
Ordered-set helper adapted from @ECqwq PR #259540.
The original repository's square-count formulas, CRT and square
quotient bound establish all the required premises without assuming
any external conjecture or any finite enumeration.
-/

namespace Ordowski224.R3Gate
open scoped BigOperators

theorem residueCount_bounds {n : ℕ} (hn : 1 < n) :
    2 ≤ residueCount n ∧ residueCount n ≤ n := by
  unfold residueCount
  rw [ite_eq_right (by omega)]
  constructor
  · have hs : ({0,1} : Finset ℕ) ⊆ (Finset.range n).image (fun k => k^2 % n) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hn, by simp [Nat.mod_eq_of_lt hn]⟩
    simpa using Finset.card_le_card hs
  · exact Finset.card_image_le.trans (Finset.card_range n).le

namespace QuotientBounds

/-- The cleared prime-power count includes an additive margin of at least one half. -/
theorem factor_count_lower (p e a r : ℕ) (hr : r ≤ p)
    (h : 2 * (p + 1) * a = p * p ^ e + (if Even e then p + 2 else 2 * p + 1)) :
    r * p ^ e + (r + 1) ≤ 2 * (r + 1) * a := by
  let correction := if Even e then p + 2 else 2 * p + 1
  have hcorrection : p + 1 ≤ correction := by
    dsimp only [correction]
    split <;> omega
  have hcoef : (p + 1) * r ≤ (r + 1) * p := by
    calc
      (p + 1) * r = p * r + r := by ring
      _ ≤ p * r + p := Nat.add_le_add_left hr _
      _ = (r + 1) * p := by ring
  apply Nat.le_of_mul_le_mul_left (c := p + 1) _ (Nat.succ_pos p)
  calc
    (p + 1) * (r * p ^ e + (r + 1)) = ((p + 1) * r) * p ^ e + (r + 1) * (p + 1) := by ring
    _ ≤ ((r + 1) * p) * p ^ e + (r + 1) * correction :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hcoef) (Nat.mul_le_mul_left _ hcorrection)
    _ = (r + 1) * (p * p ^ e + correction) := by ring
    _ = (p + 1) * (2 * (r + 1) * a) := by rw [← h]; ring

/-- Distinct increasing odd prime bases give lower bounds 3, 5, and 7. -/
theorem ordered_bounds {p q r : ℕ} (hp : p.Prime) (hop : Odd p) (hoq : Odd q)
    (hor : Odd r) (hpq : p < q) (hqr : q < r) : 3 ≤ p ∧ 5 ≤ q ∧ 7 ≤ r := by
  obtain ⟨i, hi⟩ := hop
  obtain ⟨j, hj⟩ := hoq
  obtain ⟨k, hk⟩ := hor
  have hp2 := hp.two_le
  omega

/-- Combining the ratios at 3, 5 and 7 absorbs the subtraction of one from the full count. -/
theorem scaled_count_lower (u v w a b c : ℕ)
    (hv : 5 ≤ v) (hw : 7 ≤ w)
    (ha : 3 * u + 4 ≤ 8 * a) (hb : 5 * v ≤ 12 * b) (hc : 7 * w ≤ 16 * c) :
    105 * (u * v * w) ≤ 1536 * (a * b * c - 1) := by
  let A := a * b * c
  let N := u * v * w
  have hscaled : 105 * N + 140 * (v * w) ≤ 1536 * A := by
    calc
      105 * N + 140 * (v * w) = (3 * u + 4) * (5 * v) * (7 * w) := by dsimp [N]; ring
      _ ≤ (8 * a) * (12 * b) * (16 * c) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
      _ = 1536 * A := by dsimp [A]; ring
  have hmargin : 1536 ≤ 140 * (v * w) :=
    (by decide : 1536 ≤ 140 * (5 * 7)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hv hw))
  change 105 * N ≤ 1536 * (A - 1)
  omega

/-- The quotient bound applies whether or not one of the exponents exceeds one. -/
theorem quotient_lt_214 (u v w a b c k : ℕ)
    (hv : 5 ≤ v) (hw : 7 ≤ w)
    (ha : 3 * u + 4 ≤ 8 * a) (hb : 5 * v ≤ 12 * b) (hc : 7 * w ≤ 16 * c)
    (heq : (u * v * w) ^ 2 = k * (a * b * c) * (a * b * c - 1) + 1) :
    k < 214 := by
  let A := a * b * c
  let N := u * v * w
  change N ^ 2 = k * A * (A - 1) + 1 at heq
  have hlower : 105 * N ≤ 1536 * (A - 1) := scaled_count_lower u v w a b c hv hw ha hb hc
  have hlower' : 105 * N ≤ 1536 * A :=
    hlower.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hsquare := Nat.mul_le_mul hlower' hlower
  have hprev : k * A * (A - 1) < N ^ 2 := by rw [heq]; exact Nat.lt_succ_self _
  have hcross : (k * 105 ^ 2) * N ^ 2 < 1536 ^ 2 * N ^ 2 := by
    calc
      (k * 105 ^ 2) * N ^ 2 = k * ((105 * N) * (105 * N)) := by ring
      _ ≤ k * ((1536 * A) * (1536 * (A - 1))) := Nat.mul_le_mul_left k hsquare
      _ = 1536 ^ 2 * (k * A * (A - 1)) := by ring
      _ < 1536 ^ 2 * N ^ 2 := Nat.mul_lt_mul_of_pos_left hprev (by decide)
  have hk := Nat.lt_of_mul_lt_mul_right hcross
  norm_num at hk
  omega

/-- The density of squares at an odd prime power is at most the density at its prime base. -/
theorem factor_count_upper (p e a r : ℕ) (hp : 0 < p) (he : 0 < e) (hr : r ≤ p)
    (h : 2 * (p + 1) * a = p * p ^ e + (if Even e then p + 2 else 2 * p + 1)) :
    2 * r * a ≤ (r + 1) * p ^ e := by
  let correction := if Even e then p + 2 else 2 * p + 1
  have hcorrection : correction ≤ 2 * p + 1 := by
    dsimp only [correction]
    split <;> omega
  have hcoeff : r * (2 * p + 1) ≤ (p + r + 1) * p := by
    calc
      r * (2 * p + 1) = r * p + r * (p + 1) := by ring
      _ ≤ r * p + p * (p + 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
      _ = (p + r + 1) * p := by ring
  have hterm : r * correction ≤ (p + r + 1) * p ^ e :=
    (Nat.mul_le_mul_left r hcorrection).trans
      (hcoeff.trans (Nat.mul_le_mul_left _ (Nat.le_pow he)))
  apply Nat.le_of_mul_le_mul_left (c := p + 1) _ (Nat.succ_pos p)
  calc
    (p + 1) * (2 * r * a) = r * (2 * (p + 1) * a) := by ring
    _ = r * (p * p ^ e + correction) := by rw [h]
    _ = r * p * p ^ e + r * correction := by ring
    _ ≤ r * p * p ^ e + (p + r + 1) * p ^ e := Nat.add_le_add_left hterm _
    _ = (p + 1) * ((r + 1) * p ^ e) := by ring

/-- At a repeated odd prime factor, at most half the residue classes are squares. -/
theorem repeated_factor_upper (p e a : ℕ) (hp : 3 ≤ p) (he : 2 ≤ e)
    (h : 2 * (p + 1) * a = p * p ^ e + (if Even e then p + 2 else 2 * p + 1)) :
    2 * a ≤ p ^ e := by
  let correction := if Even e then p + 2 else 2 * p + 1
  have hcorrection : correction ≤ 2 * p + 1 := by
    dsimp only [correction]
    split <;> omega
  have hsmall : 2 * p + 1 ≤ p ^ 2 := by
    have hmul := Nat.mul_le_mul_left p hp
    simp only [pow_two, Nat.mul_comm p 3] at hmul ⊢
    omega
  have hpower := Nat.pow_le_pow_right (show 0 < p by omega) he
  have hterm := hcorrection.trans (hsmall.trans hpower)
  apply Nat.le_of_mul_le_mul_left (c := p + 1) _ (Nat.succ_pos p)
  calc
    (p + 1) * (2 * a) = 2 * (p + 1) * a := by ring
    _ = p * p ^ e + correction := h
    _ ≤ p * p ^ e + p ^ e := Nat.add_le_add_left hterm _
    _ = (p + 1) * p ^ e := by ring

private theorem repeated_first_scaled (u v w a b c : ℕ)
    (ha : 2 * a ≤ u) (hb : 6 * b ≤ 4 * v) (hc : 10 * c ≤ 6 * w) :
    5 * (a * b * c) ≤ u * v * w := by
  apply Nat.le_of_mul_le_mul_left (c := 24) _ (by decide)
  calc
    24 * (5 * (a * b * c)) = (2 * a) * (6 * b) * (10 * c) := by ring
    _ ≤ u * (4 * v) * (6 * w) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 24 * (u * v * w) := by ring

/-- A repeated factor and the other two densities bound the total count by one fifth. -/
theorem scaled_count_upper (u v w a b c : ℕ)
    (ha : 6 * a ≤ 4 * u) (hb : 10 * b ≤ 6 * v) (hc : 10 * c ≤ 6 * w)
    (hrep : 2 * a ≤ u ∨ 2 * b ≤ v ∨ 2 * c ≤ w) :
    5 * (a * b * c) ≤ u * v * w := by
  rcases hrep with h | h | h
  · exact repeated_first_scaled u v w a b c h (by omega) hc
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using
      repeated_first_scaled v u w b a c h ha hc
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using
      repeated_first_scaled w u v c a b h ha hb

/-- The density bound of one fifth forces the integer quotient to exceed 25. -/
theorem quotient_gt_25 {n a k : ℕ}
    (hn : 1 < n) (hcount : 5 * a ≤ n)
    (heq : n ^ 2 = k * a * (a - 1) + 1) : 25 < k := by
  have hnpow : 1 < n ^ 2 := Nat.one_lt_pow (by decide) hn
  have ha : 0 < a := by
    by_contra! h
    have hzero : a = 0 := by omega
    simp [hzero] at heq
    omega
  by_contra! hk
  have hstep : 25 * a * (a - 1) + 1 < (5 * a) ^ 2 := by
    calc
      25 * a * (a - 1) + 1 < 25 * a * (a - 1) + 25 * a :=
        Nat.add_lt_add_left (by omega) _
      _ = 25 * a * ((a - 1) + 1) := by ring
      _ = (5 * a) ^ 2 := by rw [Nat.sub_add_cancel ha]; ring
  exact (lt_irrefl (n ^ 2)) (calc
    n ^ 2 = k * a * (a - 1) + 1 := heq
    _ ≤ 25 * a * (a - 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)) _
    _ < (5 * a) ^ 2 := hstep
    _ ≤ n ^ 2 := Nat.pow_le_pow_left hcount _)

/-- The ancestral square obstruction applies throughout the quotient range 26 through 213. -/
theorem quotient_nonsquare {n a k : ℕ} (hn : 105 ≤ n) (ha : 0 < a)
    (hlo : 25 < k) (hhi : k < 214) (heq : n ^ 2 = k * a * (a - 1) + 1)
    (impossible_square : ∀ {N A t K : ℕ}, 0 < N → 0 < A → t ^ 2 = K →
      4 < K → K < 4 * N + 5 → N ^ 2 = A * (A - 1) * K + 1 → False) :
    ¬ IsSquare k := by
  rintro ⟨t, ht⟩
  have hsq : t ^ 2 = k := by simpa only [pow_two] using ht.symm
  apply impossible_square (show 0 < n by omega) ha hsq (by omega) (by omega)
  rw [heq]
  ring

end QuotientBounds



namespace QuotientBounds
private theorem quotient_eq_64 {n a k : Nat}
    (hn : 389^3 ≤ n)
    (hlo : 389^3*n ≤ 780^3*(a-1))
    (hhi : 778^3*a ≤ 390^3*n)
    (heq : n*n = k*a*(a-1)+1) : k = 64 := by
  let l := 389^3
  let m := 780^3
  let b := 778^3
  let c := 390^3
  change l*n ≤ m*(a-1) at hlo
  change b*a ≤ c*n at hhi
  have hlo' : l*n ≤ m*a := Nat.le_trans hlo (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hupper : (k*(l*l))*(n*n) < (m*m)*(n*n) := calc
    (k*(l*l))*(n*n) = k*((l*n)*(l*n)) := by ac_rfl
    _ ≤ k*((m*a)*(m*(a-1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hlo' hlo)
    _ = (m*m)*(k*a*(a-1)) := by ac_rfl
    _ < (m*m)*(n*n) :=
      Nat.mul_lt_mul_of_pos_left (by rw [heq]; exact Nat.lt_succ_self _) (by decide)
  have hless : k*(l*l) < m*m := Nat.lt_of_mul_lt_mul_right hupper
  have hk65 : k < 65 := Nat.lt_of_not_ge (fun hk =>
    have hconst : m*m ≤ 65*(l*l) := by decide
    Nat.not_lt_of_ge (Nat.le_trans hconst (Nat.mul_le_mul_right _ hk)) hless)
  by_cases hk : 64 ≤ k
  · exact Nat.le_antisymm (Nat.le_of_lt_succ hk65) hk
  have hk63 : k ≤ 63 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hk)
  have hsq : n*n-1 ≤ 63*(a*a) := calc
    n*n-1 = k*a*(a-1) := by rw [heq, Nat.add_sub_cancel]
    _ ≤ (63*a)*a := Nat.mul_le_mul (Nat.mul_le_mul_right _ hk63) (Nat.sub_le _ _)
    _ = 63*(a*a) := by ac_rfl
  have hscaled : (b*b)*(n*n-1) ≤ (63*(c*c))*(n*n) := calc
    (b*b)*(n*n-1) ≤ (b*b)*(63*(a*a)) := Nat.mul_le_mul_left _ hsq
    _ = 63*((b*a)*(b*a)) := by ac_rfl
    _ ≤ 63*((c*n)*(c*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hhi hhi)
    _ = (63*(c*c))*(n*n) := by ac_rfl
  let gap := b*b-63*(c*c)
  have hconst : gap + 63*(c*c) = b*b := by decide
  have hdistrib : gap*(n*n) + (63*(c*c))*(n*n) = (b*b)*(n*n) := by
    rw [← Nat.add_mul, hconst]
  rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hscaled
  have hsum : gap*(n*n) + (63*(c*c))*(n*n) ≤ (b*b) + (63*(c*c))*(n*n) := calc
    _ = (b*b)*(n*n) := hdistrib
    _ ≤ (63*(c*c))*(n*n) + (b*b) := Nat.sub_le_iff_le_add.mp hscaled
    _ = _ := Nat.add_comm _ _
  have hgap : gap*(n*n) ≤ b*b := Nat.le_of_add_le_add_right hsum
  have hlarge : b*b < gap*(389^3*389^3) := by decide
  have hcontra := Nat.lt_of_lt_of_le hlarge (Nat.mul_le_mul_left gap (Nat.mul_le_mul hn hn))
  exact False.elim ((Nat.not_lt_of_ge hgap) hcontra)

theorem three_counts_quotient {u v w a b c k : Nat}
    (hu : 389 ≤ u) (hv : 389 ≤ v) (hw : 389 ≤ w)
    (ha : 389*u + 390 ≤ 780*a ∧ 778*a ≤ 390*u)
    (hb : 389*v + 390 ≤ 780*b ∧ 778*b ≤ 390*v)
    (hc : 389*w + 390 ≤ 780*c ∧ 778*c ≤ 390*w)
    (h : (u*v*w)*(u*v*w) = k*(a*b*c)*(a*b*c-1)+1) : k = 64 := by
  have hN : 389^3 ≤ u*v*w := Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw
  have hmul : 389^3*(u*v*w) + (390*389*389)*(v*w) ≤ 780^3*(a*b*c) := calc
    _ = ((389*u+390)*(389*v))*(389*w) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul]
      ac_rfl
    _ ≤ (780*a)*(780*b)*(780*c) :=
      Nat.mul_le_mul (Nat.mul_le_mul ha.1 (Nat.le_trans (Nat.le_add_right _ _) hb.1))
        (Nat.le_trans (Nat.le_add_right _ _) hc.1)
    _ = _ := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
  have hmargin : 780^3 ≤ (390*389*389)*(v*w) :=
    Nat.le_trans (by decide : 780^3 ≤ (390*389*389)*(389*389))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hv hw))
  have hlo : 389^3*(u*v*w) ≤ 780^3*(a*b*c-1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left hmargin _) hmul)
  have hhi : 778^3*(a*b*c) ≤ 390^3*(u*v*w) := calc
    _ = (778*a)*(778*b)*(778*c) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    _ ≤ (390*u)*(390*v)*(390*w) := Nat.mul_le_mul (Nat.mul_le_mul ha.2 hb.2) hc.2
    _ = _ := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
  exact quotient_eq_64 hN hlo hhi h


end QuotientBounds

private theorem square_quotient_bound {n a t : ℤ} (hn : 0 < n) (ha : 0 < a) (ht : 2 < t)
    (heq : n ^ 2 - 1 = t ^ 2 * a * (a - 1)) : 4 * n < t ^ 2 - 4 := by
  let x := t * (2 * a - 1)
  have hx : 0 < x := mul_pos (by omega) (by omega)
  have hsum : 0 < x + 2 * n := by omega
  have hprod : (x - 2 * n) * (x + 2 * n) = t ^ 2 - 4 := by
    dsimp [x]
    linear_combination -4 * heq
  have ht2 : 0 < t ^ 2 - 4 := by nlinarith [mul_pos (show 0 < t - 2 by omega) (show 0 < t + 2 by omega)]
  have hdiff : 0 < x - 2 * n := by
    by_contra! h
    have hcontra := mul_nonpos_of_nonpos_of_nonneg h hsum.le
    rw [hprod] at hcontra
    exact ht2.not_ge hcontra
  have hmul := mul_nonneg (show 0 ≤ x - 2 * n - 1 by omega) hsum.le
  nlinarith only [hprod, hdiff, hmul]



private theorem impossible_square {N A t K : ℕ}
    (hN : 0<N) (hA : 0<A) (hK : t^2=K)
    (h4 : 4<K) (hsmall : K<4*N+5)
    (he : N^2=A*(A-1)*K+1) : False := by
  have ht : 2<t := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    omega
  have heI : (N:ℤ)^2-1=(t:ℤ)^2*(A:ℤ)*((A:ℤ)-1) := by
    have hh := congrArg (fun i : ℕ => (i:ℤ)) he
    rw [← hK] at hh
    push_cast [Nat.cast_sub (show 1≤A from hA)] at hh
    linarith only [hh,show (t:ℤ)^2*(A:ℤ)*((A:ℤ)-1)=(A:ℤ)*((A:ℤ)-1)*(t:ℤ)^2 by ring]
  have hb := square_quotient_bound (by exact_mod_cast hN) (by exact_mod_cast hA) (by exact_mod_cast ht) heI
  have hb' : (4:ℤ)*(N:ℤ)<(K:ℤ)-4 := by
    rw [← show (t:ℤ)^2=(K:ℤ) by exact_mod_cast hK] 
    exact hb
  have hh : (K:ℤ)<4*(N:ℤ)+5 := by exact_mod_cast hsmall
  omega

/-- All quotient and small-base hypotheses used by the three-prime
nonsquarefree certificate branches. Inputs are actual prime-power
counts, not abstract local correction parameters. -/
theorem normalized_repeated_three {p q r e f g k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpo : 3≤p) (hpq : p<q) (hqr : q<r)
    (he : 0<e) (hf : 0<f) (hg : 0<g)
    (hrep : 1<e ∨ 1<f ∨ 1<g)
    (heq : (p^e*q^f*r^g)^2 =
      k*(residueCount (p^e)*residueCount (q^f)*residueCount (r^g))*
        (residueCount (p^e)*residueCount (q^f)*residueCount (r^g)-1)+1) :
    let D := 8*(p+1)*(q+1)*(r+1)
    let C := (p*p^e+(if Even e then p+2 else 2*p+1)) *
      (q*q^f+(if Even f then q+2 else 2*q+1)) * (r*r^g+(if Even g then r+2 else 2*r+1))
    25<k ∧ k<214 ∧ ¬IsSquare k ∧ p<8192 ∧
    D^2*((p^e*q^f*r^g)^2-1)=k*C*(C-D) := by
  dsimp only
  let U := p^e
  let V := q^f
  let W := r^g
  let a := residueCount U
  let b := residueCount V
  let c := residueCount W
  let A := a*b*c
  let N := U*V*W
  have hop := hp.odd_of_ne_two (by omega)
  have hoq := hq.odd_of_ne_two (by omega)
  have hor := hr.odd_of_ne_two (by omega)
  obtain ⟨hp3,hq5,hr7⟩ := QuotientBounds.ordered_bounds hp hop hoq hor hpq hqr
  have hU : 3≤U := hp3.trans (Nat.le_pow he)
  have hV : 5≤V := hq5.trans (Nat.le_pow hf)
  have hW : 7≤W := hr7.trans (Nat.le_pow hg)
  have hN105 : 105≤N := Nat.mul_le_mul (Nat.mul_le_mul hU hV) hW
  have hN : 1<N := by omega
  have hA : 0<A := by
    have ha := residueCount_bounds (show 1<U by omega)
    have hb := residueCount_bounds (show 1<V by omega)
    have hc := residueCount_bounds (show 1<W by omega)
    exact Nat.mul_pos (Nat.mul_pos (by dsimp [a]; omega) (by dsimp [b]; omega)) (by dsimp [c]; omega)
  have hEq : N^2=k*A*(A-1)+1 := heq
  have hpc : 2*(p+1)*a=p*U+(if Even e then p+2 else 2*p+1) := by
    simpa only [a,U,pow_succ,Nat.mul_comm p] using residueCount_odd_prime_power hp hop e
  have hqc : 2*(q+1)*b=q*V+(if Even f then q+2 else 2*q+1) := by
    simpa only [b,V,pow_succ,Nat.mul_comm q] using residueCount_odd_prime_power hq hoq f
  have hrc : 2*(r+1)*c=r*W+(if Even g then r+2 else 2*r+1) := by
    simpa only [c,W,pow_succ,Nat.mul_comm r] using residueCount_odd_prime_power hr hor g
  have hUp : k<214 := QuotientBounds.quotient_lt_214 U V W a b c k hV hW
    (QuotientBounds.factor_count_lower p e a 3 hp3 hpc)
    (by have h := QuotientBounds.factor_count_lower q f b 5 hq5 hqc; omega)
    (by have h := QuotientBounds.factor_count_lower r g c 7 hr7 hrc; omega) hEq
  have hRepCount : 2*a≤U ∨ 2*b≤V ∨ 2*c≤W := by
    rcases hrep with h | h | h
    · exact Or.inl (QuotientBounds.repeated_factor_upper p e a hp3 h hpc)
    · exact Or.inr (Or.inl (QuotientBounds.repeated_factor_upper q f b (by omega) h hqc))
    · exact Or.inr (Or.inr (QuotientBounds.repeated_factor_upper r g c (by omega) h hrc))
  have hLower : 5*A≤N := QuotientBounds.scaled_count_upper U V W a b c
    (QuotientBounds.factor_count_upper p e a 3 hp.pos he hp3 hpc)
    (QuotientBounds.factor_count_upper q f b 5 hq.pos hf hq5 hqc)
    (QuotientBounds.factor_count_upper r g c 5 hr.pos hg (by omega) hrc) hRepCount
  have hLo := QuotientBounds.quotient_gt_25 hN hLower hEq
  have hns := QuotientBounds.quotient_nonsquare hN105 hA hLo hUp hEq impossible_square
  have hpSmall : p<389 := by
    by_contra! hpLarge
    have hqLarge : 389≤q := by omega
    have hrLarge : 389≤r := by omega
    have hu : 389≤U := hpLarge.trans (Nat.le_pow he)
    have hv : 389≤V := hqLarge.trans (Nat.le_pow hf)
    have hw : 389≤W := hrLarge.trans (Nat.le_pow hg)
    have ha : 389*U+390≤780*a ∧ 778*a≤390*U :=
      ⟨QuotientBounds.factor_count_lower p e a 389 hpLarge hpc,
       QuotientBounds.factor_count_upper p e a 389 hp.pos he hpLarge hpc⟩
    have hb : 389*V+390≤780*b ∧ 778*b≤390*V :=
      ⟨QuotientBounds.factor_count_lower q f b 389 hqLarge hqc,
       QuotientBounds.factor_count_upper q f b 389 hq.pos hf hqLarge hqc⟩
    have hc : 389*W+390≤780*c ∧ 778*c≤390*W :=
      ⟨QuotientBounds.factor_count_lower r g c 389 hrLarge hrc,
       QuotientBounds.factor_count_upper r g c 389 hr.pos hg hrLarge hrc⟩
    have hh : N*N=k*A*(A-1)+1 := by simpa only [pow_two] using hEq
    have h64 := QuotientBounds.three_counts_quotient hu hv hw ha hb hc hh
    exact hns ⟨8,by rw [h64]⟩
  let D := 8*(p+1)*(q+1)*(r+1)
  let C := (p*U+(if Even e then p+2 else 2*p+1)) *
    (q*V+(if Even f then q+2 else 2*q+1)) * (r*W+(if Even g then r+2 else 2*r+1))
  have hC : D*A=C := calc
    _ = (2*(p+1)*a)*(2*(q+1)*b)*(2*(r+1)*c) := by dsimp [D,A]; ring
    _ = _ := by rw [hpc,hqc,hrc]
  have hsub : D*(A-1)=C-D := by rw [Nat.mul_sub_left_distrib,hC,mul_one]
  have heq' : N^2-1=k*A*(A-1) := by omega
  change 25<k ∧ k<214 ∧ ¬IsSquare k ∧ p<8192 ∧ D^2*(N^2-1)=k*C*(C-D)
  refine ⟨hLo,hUp,hns,by omega,?_⟩
  rw [heq',←hsub,←hC]
  ring

theorem sorted_three (s : Finset ℕ) (h : s.card=3) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ s={p,q,r} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := s.card_eq_three.mp h
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hbc with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hac with h₃ | h₃ <;>
    first | omega
          | exact ⟨a,b,c,by omega,by omega,rfl⟩
          | exact ⟨a,c,b,by omega,by omega,by ext; simp; tauto⟩
          | exact ⟨b,a,c,by omega,by omega,by ext; simp; tauto⟩
          | exact ⟨b,c,a,by omega,by omega,by ext; simp; tauto⟩
          | exact ⟨c,a,b,by omega,by omega,by ext; simp; tauto⟩
          | exact ⟨c,b,a,by omega,by omega,by ext; simp; tauto⟩



/-- Ordered actual factorization at rank three, retaining all exponents. -/
theorem odd_three_decompose {n : ℕ} (ho : Odd n) (hcard : n.primeFactors.card=3) :
    ∃ p q r e f g : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
       3≤p ∧ p<q ∧ q<r ∧ 0<e ∧ 0<f ∧ 0<g ∧
       n=p^e*q^f*r^g ∧
       residueCount n=residueCount (p^e)*residueCount (q^f)*residueCount (r^g) := by
  classical
  have hn : n≠0 := ho.pos.ne'
  obtain ⟨p,q,r,hpq,hqr,hs⟩ := sorted_three _ hcard
  have hpMem : p∈n.primeFactors := by simp [hs]
  have hqMem : q∈n.primeFactors := by simp [hs]
  have hrMem : r∈n.primeFactors := by simp [hs]
  have hp := Nat.prime_of_mem_primeFactors hpMem
  have hq := Nat.prime_of_mem_primeFactors hqMem
  have hr := Nat.prime_of_mem_primeFactors hrMem
  have hpo : p≠2 := by intro h; exact ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hpMem)
  have hp3 : 3≤p := by have := hp.two_le; omega
  let e := n.factorization p
  let f := n.factorization q
  let g := n.factorization r
  have he := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpMem)
  have hf := hq.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hqMem)
  have hg := hr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrMem)
  have hnprod := Nat.prod_primeFactors_pow_factorization hn
  have hAprod := residueCount_factorization hn
  rw [hs] at hnprod hAprod
  refine ⟨p,q,r,e,f,g,hp,hq,hr,hp3,hpq,hqr,he,hf,hg,?_,?_⟩
  · simpa [Finset.prod_insert,hpq.ne,hqr.ne,(hpq.trans hqr).ne,e,f,g,mul_assoc] using hnprod
  · simpa [Finset.prod_insert,hpq.ne,hqr.ne,(hpq.trans hqr).ne,e,f,g,mul_assoc] using hAprod

/-- The parity obstruction is independent of rank. -/
theorem even_no_divisibility {n : ℕ} (hn : 1<n) (he : Even n) :
    ¬ residueCount n*(residueCount n-1) ∣ n^2-1 := by
  intro h
  let A := residueCount n
  have hA : 1<A := (residueCount_bounds hn).1
  have h2 : 2∣A*(A-1) := by
    rcases Nat.even_or_odd A with ⟨t,ht⟩|⟨t,ht⟩
    · exact dvd_mul_of_dvd_left ⟨t,by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨t,by omega⟩ _
  have h21 := h2.trans h
  obtain ⟨t,ht⟩ := he
  have h2N : 2∣n^2 := by rw [ht]; exact ⟨2*t^2,by ring⟩
  have hbad := Nat.dvd_sub h2N h21
  have hn2 : 1≤n^2 := pow_pos (by omega : 0<n) _
  rw [show n^2-(n^2-1)=1 by omega] at hbad
  exact (by decide : ¬(2∣1)) hbad

#print axioms normalized_repeated_three
#print axioms odd_three_decompose
#print axioms even_no_divisibility
end Ordowski224.R3Gate
