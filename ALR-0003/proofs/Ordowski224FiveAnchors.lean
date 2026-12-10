import Ordowski224FiveWithThree

set_option autoImplicit false

namespace Ordowski224

/-- The quotient equation modulo the square of a prime dividing the modulus. -/
def AnchorAllowed (t k : ℕ) : Prop :=
  ∃ x : Fin (t^2), (k:ZMod (t^2))*(x.val:ZMod (t^2))*((x.val:ZMod (t^2))-1) = -1
deriving Decidable

private theorem anchor_allowed {t n a k : ℕ} (ht : 0 < t) (hn : 0 < n) (ha : 0 < a)
    (hdiv : t ∣ n) (heq : n^2-1 = k*a*(a-1)) : AnchorAllowed t k := by
  let _ : NeZero (t^2) := ⟨pow_ne_zero _ ht.ne'⟩
  have hn2 : 1 ≤ n^2 := by nlinarith
  have he := congrArg (fun x : ℕ => (x:ZMod (t^2))) heq
  push_cast [Nat.cast_sub hn2,Nat.cast_sub ha] at he
  have hnz : (n:ZMod (t^2))^2 = 0 := by
    obtain ⟨b,rfl⟩ := hdiv
    rw [Nat.cast_mul,mul_pow,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
  rw [hnz,zero_sub] at he
  refine ⟨⟨a%(t^2),Nat.mod_lt _ (pow_pos ht _)⟩,?_⟩
  change (k:ZMod (t^2))*((a%t^2:ℕ):ZMod (t^2))*(((a%t^2:ℕ):ZMod (t^2))-1) = -1
  rw [ZMod.natCast_mod]
  exact he.symm

private def exactAnchor (t a : ℕ) : ℚ :=
  (32*((t:ℚ)+1)*(t:ℚ)^a/((t:ℚ)^(a+1)+(if Even a then (t:ℚ)+2 else 2*(t:ℚ)+1)))^2

private def anchorTail (t j : ℕ) : ℚ :=
  (32*(((t:ℚ)+1)*(t:ℚ)^j/((t:ℚ)^(j+1)+2*(t:ℚ)+1)))^2

private def anchorLimit (t : ℕ) : ℚ := (32*(1+1/(t:ℚ)))^2

private theorem exact_anchor_eq {t : ℕ} (ht : t.Prime) (ho : Odd t) (a : ℕ) :
    anchorCenter t a = exactAnchor t a := by
  have hc := residueCount_odd_prime_power ht ho a
  have hcast := congrArg (fun x : ℕ => (x:ℚ)) hc
  have h1 : 0 < (t:ℚ)+1 := by positivity
  have hA : 0 < (residueCount (t^a):ℚ) := by exact_mod_cast residueCount_pos (t^a)
  unfold anchorCenter exactAnchor PowerRatio
  by_cases h : Even a
  · simp only [h,ite_true] at hcast ⊢
    push_cast at hcast
    rw [← hcast]
    congr 1
    field_simp
  · simp only [h,ite_false] at hcast ⊢
    push_cast at hcast
    rw [← hcast]
    congr 1
    field_simp

private theorem anchor_tail_bounds {t a j : ℕ} (ht : t.Prime) (ht3 : 3 ≤ t)
    (hj : 2 ≤ j) (hja : j ≤ a) :
    anchorTail t j ≤ anchorCenter t a ∧ anchorCenter t a ≤ anchorLimit t := by
  have ht0 : (0:ℚ) < t := by exact_mod_cast ht.pos
  have ho := ht.odd_of_ne_two (by omega)
  have hl := powerRatio_tail_from ht ho ht3 hja
  have hb := powerRatio_bounds ht ho ht3 (hj.trans hja)
  unfold anchorTail anchorCenter anchorLimit
  exact ⟨pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hl (by norm_num)) 2,
    pow_le_pow_left₀ (by linarith [hb.1]) (mul_le_mul_of_nonneg_left hb.2.le (by norm_num)) 2⟩

private def SafeBand (t P : ℕ) (lo hi : ℚ) (left right : ℕ) : Prop :=
  (left:ℚ) ≤ lo*gridLo P ∧ hi ≤ (right:ℚ)*gridHi P ∧
    ∀ j : Fin (right-left-1), ¬ AnchorAllowed t (left+1+j.val)
deriving Decidable

private theorem safe_band_excludes {t P k left right : ℕ} {lo hi L p : ℚ}
    (hP : 128 ≤ P) (hp : (P:ℚ) ≤ p) (h : SafeBand t P lo hi left right)
    (hlo : lo ≤ L) (hhi : L ≤ hi) (hL : 0 ≤ L) (hk : AnchorAllowed t k)
    (hl : L*gridLo p < k) (hu : (k:ℚ)*gridHi p < L) : False := by
  obtain ⟨h₁,h₂,hf⟩ := h
  have hPq : (128:ℚ) ≤ P := by exact_mod_cast hP
  have hP0 : (0:ℚ) < P := by linarith
  have hmono := grid_mono hP0 hp
  have hbase := grid_mono (by norm_num : (0:ℚ)<128) hPq
  have hPL : 0 ≤ gridLo P := (by norm_num [gridLo] : 0 ≤ gridLo 128).trans hbase.1
  have hPU : 0 ≤ gridHi P := (by norm_num [gridHi] : 0 ≤ gridHi 128).trans hbase.2
  have hLb : (left:ℚ) < k := calc
    _ ≤ lo*gridLo P := h₁
    _ ≤ L*gridLo P := mul_le_mul_of_nonneg_right hlo hPL
    _ ≤ L*gridLo p := mul_le_mul_of_nonneg_left hmono.1 hL
    _ < _ := hl
  have hUb : (k:ℚ) < right := lt_of_mul_lt_mul_right (calc
    (k:ℚ)*gridHi P ≤ k*gridHi p := mul_le_mul_of_nonneg_left hmono.2 (by positivity)
    _ < L := hu
    _ ≤ hi := hhi
    _ ≤ _ := h₂) hPU
  have hLk : left < k := by exact_mod_cast hLb
  have hUk : k < right := by exact_mod_cast hUb
  have hj : k-left-1 < right-left-1 := by omega
  have hs : left+1+(k-left-1) = k := by omega
  have hc := hf ⟨k-left-1,hj⟩
  change ¬ AnchorAllowed t (left+1+(k-left-1)) at hc
  rw [hs] at hc
  exact hc hk

private theorem anchor_certificate {t P j a k : ℕ} {p : ℚ}
    (ht : t.Prime) (ht3 : 3 ≤ t) (hP : 128 ≤ P) (hj : 2 ≤ j)
    (hp : (P:ℚ) ≤ p) (ha : 0 < a)
    (small : ∀ i : Fin j, 0 < i.val → ∃ left right : ℕ,
      SafeBand t P (exactAnchor t i.val) (exactAnchor t i.val) left right)
    {largeLeft largeRight : ℕ}
    (large : SafeBand t P (anchorTail t j) (anchorLimit t) largeLeft largeRight)
    (hk : AnchorAllowed t k) (hl : anchorCenter t a*gridLo p < k)
    (hu : (k:ℚ)*gridHi p < anchorCenter t a) : False := by
  have h0 : 0 ≤ anchorCenter t a := by unfold anchorCenter; positivity
  by_cases h : a < j
  · obtain ⟨l,r,hband⟩ := small ⟨a,h⟩ ha
    rw [← exact_anchor_eq ht (ht.odd_of_ne_two (by omega)) a] at hband
    exact safe_band_excludes hP hp hband le_rfl le_rfl h0 hk hl hu
  · obtain ⟨hL,hU⟩ := anchor_tail_bounds ht ht3 hj (by omega : j ≤ a)
    exact safe_band_excludes hP hp large hL hU h0 hk hl hu

private def bands5 (i : ℕ) : ℕ × ℕ :=
  match i with
  | 1 => (707,712)
  | 2 => (1322,1327)
  | 3 => (1422,1427)
  | _ => (1467,1472)
private def bands7 (i : ℕ) : ℕ × ℕ :=
  match i with
  | 1 => (780,785)
  | 2 => (1268,1270)
  | _ => (1319,1324)
private def bands11 (i : ℕ) : ℕ × ℕ :=
  match i with
  | 1 => (857,863)
  | 2 => (1194,1197)
  | _ => (1214,1215)

/-- Verified second-prime cutoff for the three further anchors. -/
def fiveAnchorCutoff (t : ℕ) : ℕ :=
  if t = 5 then 33685 else if t = 7 then 204894 else 55486

private theorem fixed_anchor_certificate {t a k : ℕ} {p : ℚ}
    (ht : t = 5 ∨ t = 7 ∨ t = 11) (hp : (fiveAnchorCutoff t:ℚ) ≤ p)
    (ha : 0 < a) (hk : AnchorAllowed t k) (hl : anchorCenter t a*gridLo p < k)
    (hu : (k:ℚ)*gridHi p < anchorCenter t a) : False := by
  rcases ht with rfl|rfl|rfl
  · have small : ∀ i : Fin 5, 0 < i.val → SafeBand 5 33685
        (exactAnchor 5 i.val) (exactAnchor 5 i.val) (bands5 i.val).1 (bands5 i.val).2 := by decide +kernel
    have large : SafeBand 5 33685 (anchorTail 5 5) (anchorLimit 5) 1472 1477 := by decide +kernel
    exact anchor_certificate (by decide) (by decide) (by decide) (by decide) hp ha
      (fun i hi => ⟨_,_,small i hi⟩) large hk hl hu
  · have small : ∀ i : Fin 4, 0 < i.val → SafeBand 7 204894
        (exactAnchor 7 i.val) (exactAnchor 7 i.val) (bands7 i.val).1 (bands7 i.val).2 := by decide +kernel
    have large : SafeBand 7 204894 (anchorTail 7 4) (anchorLimit 7) 1333 1338 := by decide +kernel
    exact anchor_certificate (by decide) (by decide) (by decide) (by decide) hp ha
      (fun i hi => ⟨_,_,small i hi⟩) large hk hl hu
  · have small : ∀ i : Fin 4, 0 < i.val → SafeBand 11 55486
        (exactAnchor 11 i.val) (exactAnchor 11 i.val) (bands11 i.val).1 (bands11 i.val).2 := by decide +kernel
    have large : SafeBand 11 55486 (anchorTail 11 4) (anchorLimit 11) 1216 1219 := by decide +kernel
    exact anchor_certificate (by decide) (by decide) (by decide) (by decide) hp ha
      (fun i hi => ⟨_,_,small i hi⟩) large hk hl hu

/-- Five distinct prime factors with minimum 5, 7 or 11. All exponents are arbitrary
positive integers and the only size hypothesis is the second-prime cutoff. -/
theorem five_with_small_anchor_exclusion {n t a p q r s b c d e : ℕ}
    (hform : n = t^a*p^b*q^c*r^d*s^e) (ht : t = 5 ∨ t = 7 ∨ t = 11)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : fiveAnchorCutoff t ≤ p) (htp : t < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ¬ (residueCount n*(residueCount n-1) ∣ n^2-1) := by
  rintro ⟨k,hquot⟩
  rw [mul_comm] at hquot
  rw [← mul_assoc] at hquot
  have htprime : t.Prime := by rcases ht with rfl|rfl|rfl <;> decide
  have hmin : 128 ≤ fiveAnchorCutoff t := by rcases ht with rfl|rfl|rfl <;> decide
  obtain ⟨hLo,hHi⟩ := five_anchor_window hform htprime htp hp hq hr hs
    (hmin.trans hP) hpq hqr hrs hb hc hd he hquot
  have hn : 0 < n := by
    rw [hform]
    exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos htprime.pos _) (pow_pos hp.pos _))
      (pow_pos hq.pos _)) (pow_pos hr.pos _)) (pow_pos hs.pos _)
  have hdvd : t ∣ n := by
    rw [hform]
    exact ((((dvd_pow_self t ha.ne').trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)).trans
      (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  exact fixed_anchor_certificate ht (by exact_mod_cast hP) ha
    (anchor_allowed htprime.pos hn (residueCount_pos n) hdvd hquot) hLo hHi

#print axioms five_with_small_anchor_exclusion

end Ordowski224
