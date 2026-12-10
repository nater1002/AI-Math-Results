import Ordowski224PairedDensity

set_option autoImplicit false

namespace Ordowski224

theorem quotient_mod_nine_of_three_dvd {n a k : ℕ} (hn : 0 < n) (ha : 0 < a)
    (h3 : 3 ∣ n) (heq : n^2-1 = k*a*(a-1)) : k % 9 = 4 := by
  have hN : 1 ≤ n^2 := by nlinarith
  have hc := congrArg (fun x : ℕ => (x:ZMod 9)) heq
  push_cast [Nat.cast_sub hN, Nat.cast_sub ha] at hc
  have hz : (n:ZMod 9)^2 = 0 := by
    obtain ⟨m,hm⟩ := h3
    rw [hm,Nat.cast_mul,mul_pow]
    have h : (3:ZMod 9)^2 = 0 := by decide +kernel
    change (3:ZMod 9)^2*(m:ZMod 9)^2 = 0
    rw [h,zero_mul]
  rw [hz,zero_sub] at hc
  have hl : ∀ a k : ZMod 9, k*a*(a-1) = -1 → k = 4 := by decide +kernel
  have h := congrArg ZMod.val (hl _ _ hc.symm)
  have hv : (4:ZMod 9).val = 4 := by decide +kernel
  simpa [hv] using h

private theorem anchored_window {n a k c z P : ℚ} (hP : 128 ≤ P) (ha : 1 < a)
    (hn : a < n^2) (hratio : n/a = c*z) (heq : n^2-1 = k*a*(a-1))
    (hA : 1/a ≤ 4/P^2) (hl : 1-8/P ≤ z^2) (hu : (1-8/P)*z^2 ≤ 1) :
    c^2*(1-8/P) < k ∧ k*(1-8/P-4/P^2) < c^2 := by
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  have hE : 8/P ≤ (1:ℚ)/16 := by
    apply (div_le_iff₀ hP0).mpr
    linarith
  have hT : 4/P^2 ≤ (1:ℚ)/16 := by
    apply (div_le_iff₀ (by positivity : 0 < P^2)).mpr
    nlinarith only [hP,sq_nonneg (P-128)]
  have hden : 0 < 1-8/P-4/P^2 := by linarith
  have hpo : 0 ≤ 1-8/P := by linarith
  have hA0 : 0 ≤ 1/a := by positivity
  have hA1 : 0 < 1-1/a := by
    have h := (div_lt_one ha0).mpr ha
    linarith
  have hratio2 : (n/a)^2 = c^2*z^2 := by rw [hratio,mul_pow]
  have low := (quotient_ratio_bounds ha hn heq).1
  rw [hratio2] at low
  refine ⟨(mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans_lt low, ?_⟩
  have hmult : k*(1-1/a) < c^2*z^2 := by
    rw [← hratio2]
    apply lt_of_mul_lt_mul_right ?_ (sq_nonneg a)
    have hcalc : k*(1-1/a)*a^2 = n^2-1 := by
      rw [heq]
      field_simp
    rw [hcalc,div_pow,div_mul_cancel₀ _ (by positivity : a^2 ≠ 0)]
    linarith
  have hgood : 1-8/P-4/P^2 ≤ (1-8/P)*(1-1/a) := by
    nlinarith only [hA,mul_nonneg (show 0 ≤ 8/P by positivity) hA0]
  have hZ : (1-8/P-4/P^2)*z^2 ≤ 1-1/a :=
    (mul_le_mul_of_nonneg_right hgood (sq_nonneg z)).trans (calc
      _ = ((1-8/P)*z^2)*(1-1/a) := by ring
      _ ≤ 1*(1-1/a) := mul_le_mul_of_nonneg_right hu hA1.le
      _ = _ := one_mul _)
  apply lt_of_mul_lt_mul_right ?_ hA1.le
  calc
    _ = (1-8/P-4/P^2)*(k*(1-1/a)) := by ring
    _ < (1-8/P-4/P^2)*(c^2*z^2) := mul_lt_mul_of_pos_left hmult hden
    _ = c^2*((1-8/P-4/P^2)*z^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (sq_nonneg c)

def anchorCenter (t a : ℕ) : ℚ := (32*PowerRatio t a)^2

private abbrev threeCenter := anchorCenter 3

private theorem center_lower {e : ℕ} (he : 7 ≤ e) :
    (32*((4:ℚ)*3^7/(3^8+7)))^2 ≤ threeCenter e := by
  have h := powerRatio_tail_from (p := 3) (j := 7) (by decide) (by decide) (by decide) he
  have h' : (4:ℚ)*3^7/(3^8+7) ≤ PowerRatio 3 e := by norm_num at h ⊢; exact h
  exact pow_le_pow_left₀ (by norm_num) (mul_le_mul_of_nonneg_left h' (by norm_num)) 2

private theorem center_upper {e : ℕ} (he : 7 ≤ e) : threeCenter e ≤ 16384/9 := by
  have h := powerRatio_bounds (p := 3) (by decide) (by decide) (by decide) (show 2 ≤ e by omega)
  have h' : PowerRatio 3 e ≤ (4:ℚ)/3 := by
    have hh := h.2.le
    norm_num at hh ⊢
    exact hh
  exact (pow_le_pow_left₀ (by linarith [h.1])
    (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℚ) ≤ 32)) 2).trans (by norm_num)

private def exactCenter (a : ℕ) : ℚ :=
  ((128:ℚ)*3^a/((3:ℚ)^(a+1)+(if Even a then 5 else 7)))^2

private theorem exactCenter_eq (a : ℕ) : threeCenter a = exactCenter a := by
  have hn : 8*residueCount (3^a) = 3^(a+1)+(if Even a then 5 else 7) := by
    simpa using residueCount_odd_prime_power (p := 3) (by decide) (by decide) a
  have hh : (8:ℚ)*(residueCount (3^a):ℚ) =
      (3:ℚ)^(a+1)+(if Even a then 5 else 7) := by
    exact_mod_cast hn
  have hA : (0:ℚ) < residueCount (3^a) := by exact_mod_cast residueCount_pos (3^a)
  unfold threeCenter anchorCenter exactCenter PowerRatio
  rw [← hh]
  congr 1
  field_simp
  ring

def gridLo (P : ℚ) : ℚ := 1-8/P
def gridHi (P : ℚ) : ℚ := 1-8/P-4/P^2

theorem grid_mono {p q : ℚ} (hp : 0 < p) (hpq : p ≤ q) :
    gridLo p ≤ gridLo q ∧ gridHi p ≤ gridHi q := by
  have hq : 0 < q := hp.trans_le hpq
  have h₁ := div_le_div_iff₀ hq hp |>.mpr (show (8:ℚ)*p ≤ 8*q by linarith)
  have h₀ := pow_le_pow_left₀ hp.le hpq 2
  have h₂ := div_le_div_iff₀ (by positivity : 0 < q^2) (by positivity : 0 < p^2)
    |>.mpr (show (4:ℚ)*p^2 ≤ 4*q^2 by linarith)
  unfold gridLo gridHi
  constructor <;> linarith

/-- Table endpoints at one prime cutoff apply to every larger prime. -/
private theorem checked_three_grid_bounds {a k : ℕ} {B P : ℚ} {endpoints : ℕ → ℕ × ℕ}
    (ha : 0 < a) (hB : 0 < B) (hP : B ≤ P)
    (hLo : 0 ≤ gridLo B) (hHi : 0 < gridHi B)
    (hl : threeCenter a * gridLo P < k) (hu : (k:ℚ)*gridHi P < threeCenter a)
    (guard : ∀ j : Fin 7, 0 < j.val →
      ((endpoints j.val).1:ℚ) ≤ exactCenter j.val*gridLo B ∧
      exactCenter j.val ≤ ((endpoints j.val).2:ℚ)*gridHi B)
    (tail : ∀ j, 7 ≤ j →
      ((endpoints j).1:ℚ) ≤ (32*((4:ℚ)*3^7/(3^8+7)))^2*gridLo B ∧
      16384/9 ≤ ((endpoints j).2:ℚ)*gridHi B) :
    (endpoints a).1 < k ∧ k < (endpoints a).2 := by
  have hmono := grid_mono hB hP
  have hlo := (mul_le_mul_of_nonneg_left hmono.1 (show 0 ≤ threeCenter a by
    unfold threeCenter anchorCenter; positivity)).trans_lt hl
  have hhi := (mul_le_mul_of_nonneg_left hmono.2 (show (0:ℚ) ≤ k by positivity)).trans_lt hu
  have hb : ((endpoints a).1:ℚ) < k ∧ k < ((endpoints a).2:ℚ) := by
    by_cases hsmall : a < 7
    · obtain ⟨hL,hU⟩ := guard ⟨a,hsmall⟩ ha
      rw [exactCenter_eq] at hlo hhi
      exact ⟨hL.trans_lt hlo, lt_of_mul_lt_mul_right (hhi.trans_le hU) hHi.le⟩
    · have he : 7 ≤ a := by omega
      obtain ⟨hL,hU⟩ := tail a he
      exact ⟨hL.trans_lt ((mul_le_mul_of_nonneg_right (center_lower he) hLo).trans_lt hlo),
        lt_of_mul_lt_mul_right ((hhi.trans_le (center_upper he)).trans_le hU) hHi.le⟩
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

private def endpoints (a : ℕ) : ℕ × ℕ :=
  match a with
  | 1 => (571,580)
  | 2 => (1291,1300)
  | 3 => (1534,1543)
  | 4 => (1741,1750)
  | 5 => (1777,1795)
  | 6 => (1804,1813)
  | _ => (1813,1822)

private theorem endpoints_tail {a : ℕ} (ha : 7 ≤ a) : endpoints a = (1813,1822) := by
  rw [show a = (a-7)+7 by omega]
  rfl

/-- At a second-prime lower bound of 18,908 only exponent 5 and quotient 1786 remain. -/
theorem three_grid {a k : ℕ} {P : ℚ} (ha : 0 < a) (hP : 18908 ≤ P) (hk : k % 9 = 4)
    (hl : threeCenter a * gridLo P < k) (hu : (k:ℚ)*gridHi P < threeCenter a) :
    a = 5 ∧ k = 1786 := by
  obtain ⟨hL,hU⟩ := checked_three_grid_bounds (endpoints := endpoints) ha (by norm_num) hP
    (by norm_num [gridLo]) (by norm_num [gridHi]) hl hu (by decide +kernel) (by
      intro j hj
      rw [endpoints_tail hj]
      norm_num [gridLo,gridHi])
  by_cases ht : 7 ≤ a
  · rw [endpoints_tail ht] at hL hU
    omega
  · interval_cases a <;> simp [endpoints] at hL hU <;> omega

private def endpoints9371 (a : ℕ) : ℕ × ℕ :=
  if a = 3 then (1534,1552) else if a = 6 then (1804,1822) else endpoints a

private theorem endpoints9371_tail {a : ℕ} (ha : 7 ≤ a) :
    endpoints9371 a = (1813,1822) := by
  simp [endpoints9371, show a ≠ 3 by omega, show a ≠ 6 by omega, endpoints_tail ha]

theorem three_grid_9371 {a k : ℕ} {P : ℚ} (ha : 0 < a) (hP : 9371 ≤ P) (hk : k % 9 = 4)
    (hl : threeCenter a * gridLo P < k) (hu : (k:ℚ)*gridHi P < threeCenter a) :
    (a = 3 ∧ k = 1543) ∨ (a = 5 ∧ k = 1786) ∨ (a = 6 ∧ k = 1813) := by
  obtain ⟨hL,hU⟩ := checked_three_grid_bounds (endpoints := endpoints9371) ha (by norm_num) hP
    (by norm_num [gridLo]) (by norm_num [gridHi]) hl hu (by decide +kernel) (by
      intro j hj
      rw [endpoints9371_tail hj]
      norm_num [gridLo,gridHi])
  by_cases ht : 7 ≤ a
  · rw [endpoints9371_tail ht] at hL hU
    omega
  · interval_cases a <;> simp [endpoints9371,endpoints] at hL hU <;> omega

private def endpoints4076 (a : ℕ) : ℕ × ℕ :=
  if 7 ≤ a then (1813,1831) else if a = 4 then (1741,1759) else endpoints9371 a

theorem three_grid_4076 {a k : ℕ} {P : ℚ} (ha : 0 < a) (hP : 4076 ≤ P) (hk : k % 9 = 4)
    (hl : threeCenter a * gridLo P < k) (hu : (k:ℚ)*gridHi P < threeCenter a) :
    (a = 3 ∧ k = 1543) ∨ (a = 4 ∧ k = 1750) ∨ (a = 5 ∧ k = 1786) ∨
      (a = 6 ∧ k = 1813) ∨ (8 ≤ a ∧ k = 1822) := by
  obtain ⟨hL,hU⟩ := checked_three_grid_bounds (endpoints := endpoints4076) ha (by norm_num) hP
    (by norm_num [gridLo]) (by norm_num [gridHi]) hl hu (by decide +kernel) (by
      intro j hj
      simp [endpoints4076,hj]
      norm_num [gridLo,gridHi])
  by_cases ht : 7 ≤ a
  · simp [endpoints4076,ht] at hL hU
    have hk' : k = 1822 := by omega
    have ha' : 8 ≤ a := by
      by_contra! h
      have he : a = 7 := by omega
      rw [he,hk',exactCenter_eq] at hu
      have hmono := (grid_mono (by norm_num : (0:ℚ)<4076) hP).2
      have hbound := (mul_le_mul_of_nonneg_left hmono (by norm_num : (0:ℚ) ≤ 1822)).trans_lt hu
      have hcheck : exactCenter 7 ≤ (1822:ℚ)*gridHi 4076 := by decide +kernel
      exact (not_lt_of_ge hcheck) hbound
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha',hk'⟩)))
  · interval_cases a <;> simp [endpoints4076,endpoints9371,endpoints] at hL hU <;> omega

theorem three_grid_exclusion {a k : ℕ} {P : ℚ} (ha : 0 < a) (hP : 755836 ≤ P)
    (hk : k % 9 = 4) (hl : threeCenter a * gridLo P < k)
    (hu : (k:ℚ)*gridHi P < threeCenter a) : False := by
  obtain ⟨rfl,rfl⟩ := three_grid ha (by linarith) hk hl hu
  have hmono := grid_mono (by norm_num : (0:ℚ)<755836) hP
  have hb := (mul_le_mul_of_nonneg_left hmono.2 (by norm_num : (0:ℚ) ≤ 1786)).trans_lt hu
  rw [exactCenter_eq] at hb
  exact (not_lt_of_ge (by decide +kernel)) hb


private theorem count_at_least_first_power {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : 0 < e) : (p:ℚ)+1 ≤ 2*(residueCount (p^e):ℚ) := by
  have hodd := hp.odd_of_ne_two (by omega)
  by_cases he1 : e = 1
  · subst e
    simpa using (two_count_prime hp hodd).ge
  · have h := powerRatio_two_count hp hodd hp3 (by omega : 2 ≤ e)
    have hpq : (3:ℚ) ≤ p := by exact_mod_cast hp3
    have h₁ : 0 ≤ (p:ℚ)-1 := by linarith
    have h₂ : 0 ≤ (p:ℚ)-2 := by linarith
    exact (show (p:ℚ)+1 ≤ (p:ℚ)^2-p+2 by nlinarith only [mul_nonneg h₁ h₂,hpq]).trans h

theorem five_anchor_window {n t a p q r s b c d e k : ℕ}
    (hform : n = t^a*p^b*q^c*r^d*s^e)
    (ht : t.Prime) (htp : t < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : 128 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hquot : n^2-1 = k*residueCount n*(residueCount n-1)) :
    anchorCenter t a*gridLo p < k ∧ (k:ℚ)*gridHi p < anchorCenter t a := by
  let Bp := DensityBlock.single p b
  let Bq := DensityBlock.single q c
  let Br := DensityBlock.single r d
  let Bs := DensityBlock.single s e
  let blocks := [Bp,Bq,Br,Bs]
  let m := (blocks.map DensityBlock.modulus).prod
  let Z := (blocks.map DensityBlock.ratio).prod
  let A := (residueCount n:ℚ)
  have hm : m = p^b*(q^c*(r^d*s^e)) := by simp [m,blocks,Bp,Bq,Br,Bs,DensityBlock.modulus]
  have hvp : Bp.valid := ⟨hp,by omega,hb⟩
  have hvq : Bq.valid := ⟨hq,by omega,hc⟩
  have hvr : Br.valid := ⟨hr,by omega,hd⟩
  have hvs : Bs.valid := ⟨hs,by omega,he⟩
  have hv : ∀ f ∈ blocks, DensityBlock.valid f := by
    simp only [blocks,List.mem_cons,List.not_mem_nil,or_false]
    intro f hf
    rcases hf with rfl|rfl|rfl|rfl <;> assumption
  have cp {x y i j : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x < y) :
      (x^i).Coprime (y^j) := (((Nat.coprime_primes hx hy).mpr hxy.ne).pow_left i).pow_right j
  have hcop : blocks.Pairwise (fun x y => x.modulus.Coprime y.modulus) := by
    simp [blocks,Bp,Bq,Br,Bs,DensityBlock.modulus]
    exact ⟨⟨cp hp hq hpq,cp hp hr (hpq.trans hqr),cp hp hs (hpq.trans (hqr.trans hrs))⟩,
      ⟨cp hq hr hqr,cp hq hs (hqr.trans hrs)⟩,cp hr hs hrs⟩
  obtain ⟨_,hratio,hcount⟩ := grouped_density blocks hv hcop
  change (m:ℚ)/residueCount m = (2:ℚ)^(1+1+1+1)*Z at hratio
  norm_num at hratio
  change residueCount m = _ at hcount
  simp only [blocks,Bp,Bq,Br,Bs,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    DensityBlock.modulus,mul_one] at hcount
  have hnform : n = t^a*m := by rw [hform,hm]; ring
  have hm0 : 0 < m := by rw [hm]; exact mul_pos (pow_pos hp.pos _) (mul_pos (pow_pos hq.pos _)
    (mul_pos (pow_pos hr.pos _) (pow_pos hs.pos _)))
  have hn0 : 0 < n := by rw [hnform]; exact mul_pos (pow_pos ht.pos _) hm0
  let _ : NeZero (t^a) := ⟨pow_ne_zero _ ht.ne_zero⟩
  let _ : NeZero m := ⟨hm0.ne'⟩
  have hcop₃ : (t^a).Coprime m := by
    rw [hm]
    exact (cp ht hp htp).mul_right
      ((cp ht hq (htp.trans hpq)).mul_right
        ((cp ht hr (htp.trans (hpq.trans hqr))).mul_right (cp ht hs (htp.trans (hpq.trans (hqr.trans hrs))))))
  have hAprod : residueCount n = residueCount (t^a)*residueCount m := by
    rw [hnform,residueCount_mul hcop₃]
  have hA₃ : (0:ℚ) < residueCount (t^a) := by exact_mod_cast residueCount_pos (t^a)
  have hAm : (0:ℚ) < residueCount m := by exact_mod_cast residueCount_pos m
  have hfact : (n:ℚ)/A = (32*PowerRatio t a)*Z := by
    dsimp [A]
    rw [hAprod,hnform]
    push_cast
    rw [← div_mul_div_comm, hratio]
    unfold PowerRatio
    field_simp
    ring
  have hpQ : (128:ℚ) ≤ p := by exact_mod_cast hP
  have hp0 : (0:ℚ) < p := by linarith
  have hpqQ : (p:ℚ) ≤ q := by exact_mod_cast hpq.le
  have hA1 := count_at_least_first_power hp (by omega) hb
  have hA2 := count_at_least_first_power hq (by omega) hc
  have hAq : (p:ℚ)/2 ≤ residueCount (p^b) := by linarith
  have hAq' : (p:ℚ)/2 ≤ residueCount (q^c) := by linarith
  have hlargeA : (p:ℚ)^2/4 ≤ A := by
    have hL := mul_le_mul hAq hAq' (by positivity : (0:ℚ) ≤ p/2)
      (show (0:ℚ) ≤ residueCount (p^b) by positivity)
    have hcountA : (residueCount (p^b):ℚ)*(residueCount (q^c):ℚ) ≤ A := by
      dsimp [A]
      rw [hAprod,hcount]
      push_cast
      have hx : (1:ℚ) ≤ residueCount (t^a) := by exact_mod_cast residueCount_pos (t^a)
      have hy : (1:ℚ) ≤ residueCount (r^d) := by exact_mod_cast residueCount_pos (r^d)
      have hz : (1:ℚ) ≤ residueCount (s^e) := by exact_mod_cast residueCount_pos (s^e)
      have ht := mul_le_mul hx (mul_le_mul_of_nonneg_left (mul_le_mul hy hz (by norm_num)
        (by positivity)) (by positivity : (0:ℚ) ≤ residueCount (q^c))) (by positivity) (by positivity)
      calc
        _ = 1*((residueCount (p^b):ℚ)*((residueCount (q^c):ℚ)*(1*1))) := by ring
        _ ≤ _ := mul_le_mul hx (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul hy hz (by norm_num) (by positivity)) (by positivity)) (by positivity))
          (by positivity) (by positivity)
    nlinarith only [hL,hcountA]
  have hAInv : 1/A ≤ 4/(p:ℚ)^2 := by
    have HH := one_div_le_one_div_of_le (by positivity : (0:ℚ) < (p:ℚ)^2/4) hlargeA
    exact HH.trans_eq (by ring)
  have hAgt : 1 < A := by
    nlinarith only [hlargeA,hpQ,sq_nonneg ((p:ℚ)-128)]
  have hAupper : A ≤ (n:ℚ) := by
    dsimp [A]
    exact_mod_cast (show residueCount n ≤ n by
      rw [residueCount,ite_eq_right hn0.ne']
      exact Finset.card_image_le.trans (by simp))
  have hnQ : 0 < (n:ℚ) := by exact_mod_cast hn0
  have hnsq : A < (n:ℚ)^2 := by
    nlinarith only [hAupper,mul_pos (sub_pos.mpr (hAgt.trans_le hAupper)) hnQ]
  have hn2 : 1 ≤ n^2 := by nlinarith
  have hquotQ := congrArg (fun x : ℕ => (x:ℚ)) hquot
  push_cast [Nat.cast_sub hn2,Nat.cast_sub (residueCount_pos n)] at hquotQ
  let factors := blocks.map (fun f => (f.ratio,1/(p:ℚ)))
  have hdom : ∀ f ∈ blocks, f.error ≤ 1/(p:ℚ) := by
    have h₁ : (p:ℚ) ≤ r := by exact_mod_cast (show p ≤ r by omega)
    have h₂ : (p:ℚ) ≤ s := by exact_mod_cast (show p ≤ s by omega)
    simp only [blocks,List.mem_cons,List.not_mem_nil,or_false]
    intro f hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact le_rfl
    · exact one_div_le_one_div_of_le hp0 hpqQ
    · exact one_div_le_one_div_of_le hp0 h₁
    · exact one_div_le_one_div_of_le hp0 h₂
  have hfactors : ∀ t ∈ factors++factors, 0 ≤ t.2 ∧ 1-t.2 ≤ t.1 ∧ t.1 ≤ 1+t.2 := by
    intro t ht
    have ht' := (List.mem_append.mp ht).elim id id
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨_,hl,hu⟩ := densityBlock_interval f (hv f hf)
    have hD := hdom f hf
    exact ⟨by positivity,(by linarith : 1-1/(p:ℚ) ≤ 1-f.error).trans hl,
      hu.trans (by linarith)⟩
  have hsum : ((factors++factors).map Prod.snd).sum = 8/(p:ℚ) := by
    simp [factors,blocks]
    ring
  have hZeq : ((factors++factors).map Prod.fst).prod = Z^2 := by
    simp [factors,Z,List.map_map,Function.comp_def,pow_two]
  have hprod := product_density_bounds (factors++factors) hfactors (by
    rw [hsum,div_le_one hp0]; linarith)
  change 1-((factors++factors).map Prod.snd).sum ≤ ((factors++factors).map Prod.fst).prod ∧ _ at hprod
  have hZ : 1-8/(p:ℚ) ≤ Z^2 ∧ (1-8/(p:ℚ))*Z^2 ≤ 1 := by
    simpa only [hsum,hZeq] using hprod
  exact anchored_window hpQ hAgt hnsq hfact hquotQ hAInv hZ.1 hZ.2

private theorem three_five_window {n a p q r s b c d e k : ℕ}
    (hform : n = 3^a*p^b*q^c*r^d*s^e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : 128 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hquot : n^2-1 = k*residueCount n*(residueCount n-1)) :
    k % 9 = 4 ∧ threeCenter a*gridLo p < k ∧ (k:ℚ)*gridHi p < threeCenter a := by
  have hn : 0 < n := by
    rw [hform]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (pow_pos hp.pos _))
      (pow_pos hq.pos _)) (pow_pos hr.pos _)) (pow_pos hs.pos _)
  have h₃ : 3 ∣ n := by
    rw [hform]
    exact ((((dvd_pow_self 3 ha.ne').trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)).trans
      (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  exact ⟨quotient_mod_nine_of_three_dvd hn (residueCount_pos n) h₃ hquot,
    five_anchor_window hform (by decide) (by omega) hp hq hr hs hP hpq hqr hrs hb hc hd he hquot⟩

/-- Five distinct primes, least prime 3 and second prime at least 18,908.
Any candidate has exponent 5 at 3 and quotient 1786. -/
theorem five_with_three_reduction {n a p q r s b c d e k : ℕ}
    (hform : n = 3^a*p^b*q^c*r^d*s^e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : 18908 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hquot : n^2-1 = k*residueCount n*(residueCount n-1)) : a = 5 ∧ k = 1786 := by
  obtain ⟨hk,hl,hu⟩ := three_five_window hform hp hq hr hs (by omega) hpq hqr hrs ha hb hc hd he hquot
  exact three_grid ha (by exact_mod_cast hP) hk hl hu

theorem five_with_three_reduction_9371 {n a p q r s b c d e k : ℕ}
    (hform : n = 3^a*p^b*q^c*r^d*s^e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : 9371 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hquot : n^2-1 = k*residueCount n*(residueCount n-1)) :
    (a = 3 ∧ k = 1543) ∨ (a = 5 ∧ k = 1786) ∨ (a = 6 ∧ k = 1813) := by
  obtain ⟨hk,hl,hu⟩ := three_five_window hform hp hq hr hs (by omega) hpq hqr hrs ha hb hc hd he hquot
  exact three_grid_9371 ha (by exact_mod_cast hP) hk hl hu

theorem five_with_three_reduction_4076 {n a p q r s b c d e k : ℕ}
    (hform : n = 3^a*p^b*q^c*r^d*s^e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : 4076 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hquot : n^2-1 = k*residueCount n*(residueCount n-1)) :
    (a = 3 ∧ k = 1543) ∨ (a = 4 ∧ k = 1750) ∨ (a = 5 ∧ k = 1786) ∨
      (a = 6 ∧ k = 1813) ∨ (8 ≤ a ∧ k = 1822) := by
  obtain ⟨hk,hl,hu⟩ := three_five_window hform hp hq hr hs (by omega) hpq hqr hrs ha hb hc hd he hquot
  exact three_grid_4076 ha (by exact_mod_cast hP) hk hl hu

/-- An unconditional second-smallest-prime cutoff for the branch with least prime 3. -/
theorem five_with_three_exclusion {n a p q r s b c d e : ℕ}
    (hform : n = 3^a*p^b*q^c*r^d*s^e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : 755836 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ¬ (residueCount n*(residueCount n-1) ∣ n^2-1) := by
  rintro ⟨k,hquot⟩
  rw [mul_comm] at hquot
  rw [← mul_assoc] at hquot
  obtain ⟨hk,hl,hu⟩ := three_five_window hform hp hq hr hs (by omega) hpq hqr hrs ha hb hc hd he hquot
  exact three_grid_exclusion ha (by exact_mod_cast hP) hk hl hu

#print axioms quotient_mod_nine_of_three_dvd
#print axioms three_grid
#print axioms three_grid_9371
#print axioms three_grid_4076
#print axioms three_grid_exclusion
#print axioms five_with_three_reduction
#print axioms five_with_three_reduction_9371
#print axioms five_with_three_reduction_4076
#print axioms five_with_three_exclusion

end Ordowski224
