import Ordowski224AlignedDivisors
import Ordowski224PairedDensity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.PrimePow

set_option autoImplicit false

namespace Ordowski224

open scoped BigOperators

private def localRatio (p e : ℕ) : ℚ :=
  (p:ℚ)^e/(residueCount (p^e):ℚ)

private def localDensity (p e : ℕ) : ℚ := (localRatio p e)^3/(p:ℚ)^e

private def firstDensity (p : ℚ) : ℚ := 8*p^2/(p+1)^3

private theorem first_density_antitone {x y : ℚ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    firstDensity y ≤ firstDensity x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hYr : 3 ≤ y := hx.trans hxy
  have hxy9 : 9 ≤ x*y := by
    nlinarith only [mul_nonneg (show 0 ≤ x-3 by linarith) (show 0 ≤ y-3 by linarith),hx,hYr]
  have hsum : x+y ≤ x*y := by
    nlinarith only [mul_nonneg (show 0 ≤ x-2 by linarith) (show 0 ≤ y-2 by linarith),hx,hYr]
  have hf : 0 ≤ x^2*y^2-3*x*y-x-y := by
    nlinarith only [hsum, mul_nonneg (show 0 ≤ x*y - 4 by linarith) (show 0 ≤ x*y by positivity)]
  unfold firstDensity
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hf]

private theorem count_prime_two {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    (2:ℚ)*(residueCount p:ℚ) = (p:ℚ)+1 := two_count_prime hp (hp.odd_of_ne_two (by omega))

private theorem local_ratio_bounds {p e : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (he : 0 < e) : (3:ℚ)/2 ≤ localRatio p e ∧ localRatio p e ≤ 2*(1+1/(p:ℚ)) := by
  have hpr : (3:ℚ) ≤ p := by exact_mod_cast h3
  have hp0 : (0:ℚ) < p := by linarith
  by_cases h : e = 1
  · subst e
    have heq : localRatio p 1 = 2*(p:ℚ)/((p:ℚ)+1) := by
      unfold localRatio
      simp only [pow_one]
      have hr := count_prime_two hp h3
      have hf : (residueCount p:ℚ) = ((p:ℚ)+1)/2 := by linarith
      rw [hf]
      field_simp
    rw [heq]
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      linarith
    · have hf : 2*(p:ℚ)/((p:ℚ)+1) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have h0 : 0 ≤ 1/(p:ℚ) := by positivity
      exact hf.trans (by linarith)
  · have hB := powerRatio_bounds hp (hp.odd_of_ne_two (by omega)) h3 (by omega : 2 ≤ e)
    have heq : localRatio p e = 2*PowerRatio p e := by unfold localRatio PowerRatio; ring
    rw [heq]
    constructor <;> linarith [hB.1,hB.2]

private theorem local_count_lower {p e : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (he : 0 < e) : ((p:ℚ)+1)/2 ≤ residueCount (p^e) := by
  have hpr : (3:ℚ) ≤ p := by exact_mod_cast h3
  by_cases h : e = 1
  · subst e
    have hq := count_prime_two hp h3
    rw [pow_one]
    linarith
  · have hb := powerRatio_two_count hp (hp.odd_of_ne_two (by omega)) h3 (by omega : 2 ≤ e)
    nlinarith only [hb,hpr,mul_nonneg (show (0:ℚ) ≤ p-1 by linarith)
      (show (0:ℚ) ≤ p-2 by linarith)]

private theorem local_density_of_one {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    localDensity p 1 = firstDensity p := by
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hf : (residueCount p:ℚ) = ((p:ℚ)+1)/2 := by linarith [count_prime_two hp h3]
  simp only [localDensity,localRatio,pow_one,hf,firstDensity]
  field_simp
  ring

private theorem local_density_tail {p e j : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (he : 0 < e) (hj : j ≤ e) :
    localDensity p e ≤ 8*(1+1/(p:ℚ))^3/(p:ℚ)^j := by
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hp1 : (1:ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hb := local_ratio_bounds hp h3 he
  have hR : 0 ≤ localRatio p e := by linarith [hb.1]
  have h_pow := pow_le_pow_left₀ hR hb.2 3
  rw [mul_pow] at h_pow
  change localDensity p e ≤ _
  unfold localDensity
  exact (div_le_div_of_nonneg_right h_pow (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hp1 hj))

private theorem local_density_five {p e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (he : 0 < e) :
    localDensity p e ≤ firstDensity p := by
  have h3 : 3 ≤ p := by omega
  by_cases h : e = 1
  · rw [h,local_density_of_one hp h3]
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hp5 : (5:ℚ) ≤ p := by exact_mod_cast h5
  let z := 1+1/(p:ℚ)
  have hz : 0 < z := by dsimp [z]; positivity
  have hlim : z ≤ 6/5 := by
    have h0 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<5) hp5
    dsimp [z]
    linarith
  have hpow : z^6 ≤ (p:ℚ) := (pow_le_pow_left₀ hz.le hlim 6).trans ((by norm_num : (6/5:ℚ)^6 ≤ 5).trans hp5)
  have hG : firstDensity p = 8/((p:ℚ)*z^3) := by unfold firstDensity z; field_simp
  refine (local_density_tail hp h3 he (by omega : 2 ≤ e)).trans ?_
  change 8*z^3/(p:ℚ)^2 ≤ firstDensity p
  rw [hG]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have H := mul_le_mul_of_nonneg_left hpow (show (0:ℚ) ≤ 8*p by positivity)
  nlinarith only [H]

private theorem local_density_three {e : ℕ} (he : 0 < e) :
    localDensity 3 e ≤ 81/64 := by
  by_cases h : e = 1
  · rw [h,local_density_of_one (by decide) (by decide)]
    norm_num [firstDensity]
  by_cases h2 : e = 2
  · subst e
    have h9 : residueCount 9 = 4 := by decide +kernel
    norm_num [localDensity,localRatio,h9]
  have hh := local_density_tail (p := 3) (by decide) (by decide) he (by omega : 3 ≤ e)
  exact hh.trans (by norm_num)

private def small : Finset ℕ := {3,5,7,11}

private def factorWeight (w3 w5 : ℚ) (p : ℕ) : ℚ :=
  if p = 3 then w3 else if p = 5 then w5 else if p = 7 then 4/5 else if p = 11 then 9/16 else 1/2

private theorem density_benchmark (S : Finset ℕ) (f : ℕ → ℚ) (w3 w5 : ℚ)
    (h3 : 1/2 ≤ w3) (h5 : 1/2 ≤ w5) (hS : 5 ≤ S.card)
    (h : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ factorWeight w3 w5 p) :
    ∏ p ∈ S, f p ≤ (1/2)*w3*w5*(4/5)*(9/16) := by
  let g := fun p => 2*factorWeight w3 w5 p
  have hg : ∀ p, 1 ≤ g p := by
    intro p
    dsimp [g,factorWeight]
    split <;> try linarith
    split <;> try linarith
    split <;> norm_num
    split <;> norm_num
  have he : ∀ p ∈ S, f p ≤ (1/2)*g p := by
    intro p hp
    dsimp [g]
    linarith [(h p hp).2]
  have he' := Finset.prod_le_prod₀ (fun p hp => (h p hp).1) he
  have hsame : ∏ p ∈ S, g p = ∏ p ∈ S∩small, g p := by
    symm
    apply Finset.prod_subset_one_on_sdiff (Finset.inter_subset_left)
    · intro p hp
      have hp' := Finset.mem_sdiff.mp hp
      have hh : p ∉ small := by
        intro hh; exact hp'.2 (Finset.mem_inter.mpr ⟨hp'.1,hh⟩)
      simp [small] at hh
      simp [g,factorWeight,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
    · intro _ _
      rfl
  have hgr : ∏ p ∈ S∩small, g p ≤ ∏ p ∈ small, g p :=
    Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
      (fun p _ => (by norm_num : (0:ℚ) ≤ 1).trans (hg p)) (fun p _ _ => hg p)
  rw [Finset.prod_mul_distrib,Finset.prod_const, hsame] at he'
  refine he'.trans ((mul_le_mul
    (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) hS)
    hgr (Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ) ≤ 1).trans (hg p)) (by positivity)).trans ?_)
  simp [small,g,factorWeight]
  ring_nf
  exact le_rfl

private def countWeight (p : ℕ) : ℚ :=
  if p = 3 then 2/7 else if p = 5 then 3/7 else if p = 7 then 4/7 else if p = 11 then 6/7 else 1

private theorem count_benchmark (S : Finset ℕ) (f : ℕ → ℚ)
    (hS : 5 ≤ S.card) (h : ∀ p ∈ S, 7*countWeight p ≤ f p) :
    1008 ≤ ∏ p ∈ S, f p := by
  have hg : ∀ p, 0 ≤ countWeight p ∧ countWeight p ≤ 1 := by
    intro p; unfold countWeight
    split <;> norm_num
    split <;> norm_num
    split <;> norm_num
    split <;> norm_num
  have hd := Finset.prod_le_prod₀ (fun p _ => mul_nonneg (by norm_num) (hg p).1) h
  have hsame : ∏ p ∈ S, countWeight p = ∏ p ∈ S∩small, countWeight p := by
    symm
    apply Finset.prod_subset_one_on_sdiff Finset.inter_subset_left
    · intro p hp
      have hp' := Finset.mem_sdiff.mp hp
      have hh : p ∉ small := by
        intro hh; exact hp'.2 (Finset.mem_inter.mpr ⟨hp'.1,hh⟩)
      simp [small] at hh
      simp [countWeight,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
    · intro _ _
      rfl
  have hl : ∏ p ∈ small, countWeight p ≤ ∏ p ∈ S∩small, countWeight p :=
    Finset.prod_le_prod_of_subset_of_le_one₀ Finset.inter_subset_right (fun p _ => (hg p).1)
      (fun p _ _ => (hg p).2)
  rw [Finset.prod_mul_distrib, Finset.prod_const, hsame] at hd
  have hq := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 7) hS) hl
    (Finset.prod_nonneg fun p _ => (hg p).1) (by positivity)
  exact (show (1008:ℚ) ≤ (7:ℚ)^5*(∏ p ∈ small, countWeight p) by norm_num [small,countWeight])
    |>.trans (hq.trans hd)

private theorem primes_small_cases {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ 13 ≤ p := by
  have hc : (List.range 13).filter (fun t => decide (t.Prime ∧ 3 ≤ t)) = [3,5,7,11] := by decide +kernel
  by_cases h : p < 13
  · have hm : p ∈ [3,5,7,11] := by
      rw [← hc]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr h,decide_eq_true ⟨hp,h3⟩⟩
    simpa [or_assoc] using (Or.inl hm : (_ ∨ 13 ≤ p))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

private theorem factorization_exponent_pos {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := Nat.pos_of_ne_zero (by
  have h : p ∈ n.factorization.support := by simpa using hp
  exact Finsupp.mem_support_iff.mp h)

private theorem odd_prime_at_factor {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) :
    3 ≤ p := by
  have h := (Nat.prime_of_mem_primeFactors hp).two_le
  have he : p ≠ 2 := by
    rintro rfl
    obtain ⟨j,hj⟩ := ho
    obtain ⟨k,hk⟩ := Nat.dvd_of_mem_primeFactors hp
    omega
  omega

private theorem cast_count_product {n : ℕ} (hn : n ≠ 0) :
    (residueCount n:ℚ) = ∏ p ∈ n.primeFactors, (residueCount (p^n.factorization p):ℚ) := by
  exact_mod_cast residueCount_factorization hn

private theorem cast_n_product {n : ℕ} (hn : n ≠ 0) :
    (n:ℚ) = ∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p := by
  exact_mod_cast Nat.prod_primeFactors_pow_factorization hn

private theorem density_product {n : ℕ} (hn : n ≠ 0) :
    (n:ℚ)^2/(residueCount n:ℚ)^3 =
      ∏ p ∈ n.primeFactors, localDensity p (n.factorization p) := by
  have hEq (p : ℕ) (hp : p ∈ n.primeFactors) : localDensity p (n.factorization p) =
      ((p:ℚ)^(n.factorization p))^2/(residueCount (p^n.factorization p):ℚ)^3 := by
    have h₀ : (0:ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have h₁ : (0:ℚ) < residueCount (p^n.factorization p) := by
      exact_mod_cast residueCount_pos (p^n.factorization p)
    unfold localDensity localRatio
    field_simp
  rw [Finset.prod_congr rfl hEq, Finset.prod_div_distrib, Finset.prod_pow,Finset.prod_pow]
  rw [← cast_n_product hn,← cast_count_product hn]

private theorem count_dvd_from_factor {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    residueCount (p^n.factorization p) ∣ residueCount n := by
  rw [residueCount_factorization hn]
  exact Finset.dvd_prod_of_mem _ hp

theorem many_prime_count_density {n : ℕ} (hn : n ≠ 0) (ho : Odd n)
    (hS : 5 ≤ n.primeFactors.card) :
    (1008:ℚ) ≤ residueCount n ∧
      (n:ℚ)^2/(residueCount n:ℚ)^3 ≤ 1/3 ∧
      ((Odd (residueCount n) ∨ ¬3 ∣ residueCount n) →
        (n:ℚ)^2/(residueCount n:ℚ)^3 ≤ 1/6) := by
  have cnt (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((p:ℚ)+1)/2 ≤ (residueCount (p^n.factorization p):ℚ) :=
    local_count_lower (Nat.prime_of_mem_primeFactors hp) (odd_prime_at_factor ho hp)
      (factorization_exponent_pos hp)
  have hA : (1008:ℚ) ≤ residueCount n := by
    rw [cast_count_product hn]
    apply count_benchmark _ _ hS
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rcases primes_small_cases hpr (odd_prime_at_factor ho hp) with rfl|rfl|rfl|rfl|hl
    all_goals
      apply le_trans _ (cnt _ hp)
      norm_num [countWeight]
    have hpq : (13:ℚ) ≤ p := by exact_mod_cast hl
    have his : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 11 := by omega
    simp [his.1,his.2.1,his.2.2.1,his.2.2.2]
    linarith
  have hDensity (mode : ℕ) (hm : mode=0 ∨ (mode=1 ∧ Odd (residueCount n)) ∨
      (mode=2 ∧ ¬3 ∣ residueCount n)) :
      (n:ℚ)^2/(residueCount n:ℚ)^3 ≤ (1/2)*(if mode=1 then 3/4 else 81/64)*
        (if mode=2 then 9/16 else 15/16)*(4/5)*(9/16) := by
    rw [density_product hn]
    apply density_benchmark _ _ _ _ (by split <;> norm_num) (by split <;> norm_num) hS
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have h3p := odd_prime_at_factor ho hp
    have he := factorization_exponent_pos hp
    have hp0 : (0:ℚ) < p := by exact_mod_cast hprime.pos
    have hC : (0:ℚ) < residueCount (p^n.factorization p) := by
      exact_mod_cast residueCount_pos (p^n.factorization p)
    refine ⟨by unfold localDensity localRatio; positivity,?_⟩
    rcases primes_small_cases hprime h3p with rfl|rfl|rfl|rfl|h13
    · simp only [factorWeight,ite_true]
      split
      · rename_i h1
        have hOdd : Odd (residueCount n) := by rcases hm with h|h|h <;> aesop
        have hd := count_dvd_from_factor hn hp
        have he3 : 3 ≤ n.factorization 3 := by
          by_contra! h
          interval_cases n.factorization 3 <;> norm_num at hd he
          · obtain ⟨j,hj⟩ := hOdd
            have hA : residueCount 3 = 2 := by decide +kernel
            rw [hA] at hd
            obtain ⟨k,hk⟩ := hd
            omega
          · obtain ⟨j,hj⟩ := hOdd
            have hA : residueCount 9 = 4 := by decide +kernel
            rw [hA] at hd
            obtain ⟨k,hk⟩ := hd
            omega
        exact (local_density_tail hprime h3p he he3).trans (by norm_num)
      · exact local_density_three he
    · norm_num [factorWeight]
      split
      · rename_i h2
        have hNot : ¬3 ∣ residueCount n := by rcases hm with h|h|h <;> aesop
        have he2 : 2 ≤ n.factorization 5 := by
          by_contra! h
          have h1 : n.factorization 5 = 1 := by omega
          have hd := count_dvd_from_factor hn hp
          rw [h1,show residueCount (5^1) = 3 by decide +kernel] at hd
          exact hNot hd
        exact (local_density_tail hprime h3p he he2).trans (by norm_num)
      · exact (local_density_five hprime (by decide) he).trans (by norm_num [firstDensity])
    · exact (local_density_five hprime (by decide) he).trans (by norm_num [firstDensity,factorWeight])
    · exact (local_density_five hprime (by decide) he).trans (by norm_num [firstDensity,factorWeight])
    · have hpq : (13:ℚ) ≤ p := by exact_mod_cast h13
      have his : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 11 := by omega
      simp [factorWeight,his.1,his.2.1,his.2.2.1,his.2.2.2]
      exact (local_density_five hprime (by omega) he).trans
        ((first_density_antitone (by norm_num) hpq).trans (by norm_num [firstDensity]))
  refine ⟨hA, (hDensity 0 (Or.inl rfl)).trans (by norm_num), ?_⟩
  intro h
  rcases h with hOdd|hNot
  · exact (hDensity 1 (Or.inr (Or.inl ⟨rfl,hOdd⟩))).trans (by norm_num)
  · exact (hDensity 2 (Or.inr (Or.inr ⟨rfl,hNot⟩))).trans (by norm_num)

theorem odd_count_ratio {n : ℕ} (hn : n ≠ 0) (ho : Odd n) :
    (3/2:ℚ)^n.primeFactors.card ≤ (n:ℚ)/(residueCount n:ℚ) ∧
    (n:ℚ)/(residueCount n:ℚ) ≤ (3:ℚ)^n.primeFactors.card := by
  have hEq : (n:ℚ)/(residueCount n:ℚ) = ∏ p ∈ n.primeFactors, localRatio p (n.factorization p) := by
    simp only [localRatio,Finset.prod_div_distrib,← cast_count_product hn,← cast_n_product hn]
  rw [hEq, ←Finset.prod_const, ←Finset.prod_const]
  constructor
  · exact Finset.prod_le_prod₀ (by intro _ _; norm_num) fun p hp =>
      (local_ratio_bounds (Nat.prime_of_mem_primeFactors hp) (odd_prime_at_factor ho hp)
        (factorization_exponent_pos hp)).1
  · apply Finset.prod_le_prod₀
    · intro p hp
      exact (by norm_num : (0:ℚ) ≤ 3/2).trans
        (local_ratio_bounds (Nat.prime_of_mem_primeFactors hp) (odd_prime_at_factor ho hp)
          (factorization_exponent_pos hp)).1
    · intro p hp
      have hp3 := odd_prime_at_factor ho hp
      have hpq : (3:ℚ) ≤ p := by exact_mod_cast hp3
      have hh := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<3) hpq
      exact (local_ratio_bounds (Nat.prime_of_mem_primeFactors hp) hp3
        (factorization_exponent_pos hp)).2.trans (by linarith)


theorem odd_composite_count_lower {n : ℕ} (hn1 : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) :
    4 ≤ residueCount n ∧ (2:ℤ)*(residueCount n:ℤ)-1 < n := by
  have hn : n ≠ 0 := by omega
  have hA0 : (0:ℚ) < residueCount n := by exact_mod_cast residueCount_pos n
  have hCount : 0 < n.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn1)
  have hR := (odd_count_ratio hn ho).1
  have help (hA : (4:ℚ) ≤ residueCount n) (hN : (2:ℚ) ≤ (n:ℚ)/(residueCount n:ℚ)) :
      4 ≤ residueCount n ∧ (2:ℤ)*(residueCount n:ℤ)-1 < n := by
    have hN' := (le_div_iff₀ hA0).mp hN
    have hN'' : (2:ℤ)*(residueCount n:ℤ) ≤ n := by exact_mod_cast hN'
    exact ⟨by exact_mod_cast hA,by omega⟩
  by_cases h : n.primeFactors.card = 1
  · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff n).mp
      (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
    have hodd := Odd.of_dvd_nat ho (dvd_pow_self p he.ne')
    have h3 : 3 ≤ p := by have := hp.two_le; obtain ⟨a,ha⟩ := hodd; omega
    have he2 : 2 ≤ e := by
      by_contra! hh
      have he1 : e = 1 := by omega
      rw [he1,pow_one] at hc
      exact hc hp
    have hp3 : (3:ℚ) ≤ p := by exact_mod_cast h3
    apply help
    · have hh := powerRatio_two_count hp hodd h3 he2
      nlinarith only [hh,hp3,sq_nonneg ((p:ℚ)-3)]
    · push_cast
      have hh := (powerRatio_bounds hp hodd h3 he2).1
      have heq : (p:ℚ)^e/(residueCount (p^e):ℚ) = 2*PowerRatio p e := by
        unfold PowerRatio
        ring
      rw [heq]
      linarith
  · have hr : 2 ≤ n.primeFactors.card := by omega
    apply help
    · rw [cast_count_product hn]
      have hProd : ∏ p ∈ n.primeFactors, (2:ℚ) ≤ ∏ p ∈ n.primeFactors,
          (residueCount (p^n.factorization p):ℚ) := by
        apply Finset.prod_le_prod₀ (by intro _ _; norm_num)
        intro p hp
        have h3 := odd_prime_at_factor ho hp
        have hp3 : (3:ℚ) ≤ p := by exact_mod_cast h3
        have hh := local_count_lower (Nat.prime_of_mem_primeFactors hp) h3 (factorization_exponent_pos hp)
        linarith
      rw [Finset.prod_const] at hProd
      exact (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hr).trans hProd
    · exact (show (2:ℚ) ≤ (3/2:ℚ)^2 by norm_num).trans
        ((pow_le_pow_right₀ (by norm_num) hr).trans hR)

theorem up_to_four_count_ratio {n : ℕ} (hn : n ≠ 0) (ho : Odd n)
    (h : n.primeFactors.card ≤ 4) : n ≤ 81*residueCount n := by
  have H := (odd_count_ratio hn ho).2.trans
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3) h)
  have ha : (0:ℚ) < residueCount n := by exact_mod_cast residueCount_pos n
  have He := (div_le_iff₀ ha).mp H
  norm_num at He
  exact_mod_cast He

#print axioms many_prime_count_density
#print axioms odd_count_ratio
#print axioms odd_composite_count_lower
#print axioms up_to_four_count_ratio

end Ordowski224
