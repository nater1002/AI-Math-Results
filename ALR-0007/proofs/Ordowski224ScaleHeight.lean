import Ordowski224ScaleCounts

set_option autoImplicit false

namespace Ordowski224.Scales

private theorem quotient_input {n K : ℕ} (hn : 1 < n) (ho : Odd n)
    (hr : 5 ≤ n.primeFactors.card)
    (hq : n^2-1 = K*residueCount n*(residueCount n-1)) :
    4 < K ∧ ¬ IsSquare K ∧ (K:ℚ) ≤ 2*9^n.primeFactors.card := by
  have hn0 : 0 < n := by omega
  let A : ℚ := residueCount n
  let r := n.primeFactors.card
  obtain ⟨ha,hd,_⟩ := many_prime_count_density hn0.ne' ho hr
  change 1008 ≤ A at ha
  change (n:ℚ)^2/A^3 ≤ 1/3 at hd
  have hp : 0 < A := by linarith
  have he : (n:ℚ)^2-1 = K*A*(A-1) := by
    have ht := congrArg (fun x : ℕ => (x:ℚ)) hq
    push_cast [Nat.cast_sub (pow_pos hn0 2), Nat.cast_sub (residueCount_pos n)] at ht
    exact ht
  have hkt : (0:ℚ) ≤ K := Nat.cast_nonneg _
  have hupper : (K:ℚ)*A^2 ≤ 2*(n:ℚ)^2 := by
    have h0 : 0 ≤ (K:ℚ)*A*(A-2) :=
      mul_nonneg (mul_nonneg hkt hp.le) (by linarith)
    nlinarith only [h0,he]
  obtain ⟨hl,hu⟩ := odd_count_ratio hn0.ne' ho
  have hlo : (2:ℚ) ≤ n/A := by
    apply le_trans _ hl
    exact (by norm_num : (2:ℚ) ≤ (3/2)^5).trans (pow_le_pow_right₀ (by norm_num) hr)
  have hN := (le_div_iff₀ hp).mp hlo
  have hK4 : 4 < K := by
    by_contra! h
    have hk : (K:ℚ) ≤ 4 := by exact_mod_cast h
    have hb := mul_le_mul_of_nonneg_right hk
      (mul_nonneg hp.le (by linarith : 0 ≤ A-1))
    nlinarith only [hb,he,ha,pow_le_pow_left₀ (by positivity) hN 2]
  refine ⟨hK4,?_,?_⟩
  · have hd' := (div_le_iff₀ (pow_pos hp 3)).mp hd
    have hkn : (K:ℚ) ≤ n := by
      apply le_of_mul_le_mul_right _ (pow_pos hp 2)
      nlinarith only [hd',hupper,mul_le_mul_of_nonneg_right hN (sq_nonneg A),
        pow_pos hp 3]
    have hnk : K ≤ n := by exact_mod_cast hkn
    rintro ⟨k,hk⟩
    have h2 : 2 < k := by nlinarith
    have ht := congrArg (fun x : ℕ => (x:ℤ)) hq
    rw [hk] at ht
    push_cast [Nat.cast_sub (pow_pos hn0 2), Nat.cast_sub (residueCount_pos n)] at ht
    have hh := square_quotient_bound (n := (n:ℤ)) (a := (residueCount n:ℤ))
      (t := (k:ℤ)) (by exact_mod_cast hn0) (by exact_mod_cast residueCount_pos n)
      (by exact_mod_cast h2) (by rw [pow_two (k:ℤ)]; exact ht)
    have hh' : (k:ℤ)^2 ≤ n := by
      rw [pow_two]
      exact_mod_cast hk ▸ hnk
    omega
  · apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    have hu' := (div_le_iff₀ hp).mp hu
    have h2 := pow_le_pow_left₀ (by positivity) hu' 2
    rw [mul_pow,←pow_mul,Nat.mul_comm r,pow_mul] at h2
    norm_num at h2
    nlinarith only [hupper,h2]

private theorem end_error {a : Point} {S K n A r : ℕ}
    (hS : 0 < S) (hK : 0 < K) (hA : 0 < A) (hn : 0 < n)
    (hu : a.u = n) (hv : a.v = S*A)
    (hr : (n:ℚ)/A ≤ 3^r) (he : n^2-1=K*A*(A-1)) :
    error S K a * n ≤ (K:ℚ)*3^r := by
  have heq : (n:ℤ)^2-1=(K:ℤ)*A*(A-1) := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) he
    push_cast [Nat.cast_sub (pow_pos hn 2),Nat.cast_sub hA] at h
    exact h
  have hg : norm S K a = -((S:ℤ)^2*((K:ℤ)*A-1)) := by
    unfold norm left right
    rw [hu,hv]
    push_cast
    linear_combination (S:ℤ)^2 * heq
  have ha : 1 ≤ (K:ℤ)*A := by exact_mod_cast (mul_pos hK hA : 0 < K*A)
  have hlim : |norm S K a| ≤ (S:ℤ)^2*((K:ℤ)*A) := by
    rw [hg,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha))]
    nlinarith [sq_nonneg (S:ℤ)]
  have hlim' : ((|norm S K a|:ℤ):ℚ) ≤ (S:ℚ)^2*(K*(A:ℚ)) := by exact_mod_cast hlim
  unfold error
  rw [hv,Nat.cast_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hr' := (div_le_iff₀ (by positivity : (0:ℚ) < A)).mp hr
  nlinarith only [mul_le_mul_of_nonneg_right hlim' (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hr' (by positivity : (0:ℚ) ≤ (S:ℚ)^2*K*A)]

private theorem scale_budget {K r t : ℕ} (ht : t ≤ 2*r) (hk : (K:ℚ) ≤ 2*9^r) :
    (8:ℚ)^t * (K*3^r) ≤ 6*1728^r := by
  calc
    _ ≤ (8:ℚ)^(2*r) * ((2*9^r)*3^r) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) ht)
        (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity) (by positivity)
    _ = 2 * 1728^r := by
      rw [pow_mul,show (1728:ℚ) = 8^2*(9*3) by norm_num,mul_pow,mul_pow]
      ring
    _ ≤ _ := by nlinarith [show (0:ℚ) < 1728^r by positivity]

/-- A uniform effective height bound. The hypotheses use the original
    image of squaring including zero, not a freely supplied candidate count. -/
theorem ordowski_two_scale_height {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hr : 5 ≤ n.primeFactors.card)
    (hd : residueCount n * (residueCount n - 1) ∣ n^2-1) :
    n ≤ (600 * 1728^n.primeFactors.card)^(2 * 7^((scaleCount n + 1)/2)) := by
  obtain ⟨K,hk⟩ := hd
  have he : n^2-1 = K*residueCount n*(residueCount n-1) := by
    rw [hk]
    ring
  obtain ⟨hkp,hns,hku⟩ := quotient_input hn ho hr he
  have hn0 : 0 < n := by omega
  obtain ⟨a,hpath,hu,hv⟩ := count_path hn0.ne' ho
  let r := n.primeFactors.card
  let S := 2^r
  let L : ℚ := 6*1728^r
  have hS : 0 < S := by dsimp [S]; positivity
  have hA := residueCount_pos n
  have hR := (odd_count_ratio hn0.ne' ho).2
  have hend := end_error hS (by omega : 0 < K) hA hn0 hu hv hR he
  have hC : (K:ℚ) ≤ K*(3:ℚ)^r :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hL1 : (3:ℚ)^r ≤ L := by
    unfold L
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 3)
      (by norm_num : (3:ℚ) ≤ 1728) r,show (0:ℚ) < 1728^r by positivity]
  have hL : 1 ≤ L := (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 3)).trans hL1
  have hw := hpath.walk hns hC hend hL (scale_budget (scaleCount_le n) hku)
  have hbound := walk_height hS hL hw
  have hstart : weight L one = 600 * 1728^r := by simp [one,weight,L]; ring
  rw [hstart] at hbound
  have hl : (n:ℚ) ≤ weight L a := by
    have hR' := (div_le_iff₀ (by positivity : (0:ℚ) < residueCount n)).mp hR
    have ha : (residueCount n:ℚ) ≤ a.v := by
      rw [hv]
      exact_mod_cast (Nat.le_mul_of_pos_left (residueCount n) hS)
    unfold weight
    apply hR'.trans
    apply mul_le_mul _ ha (by positivity) (by positivity)
    linarith
  exact_mod_cast hl.trans hbound

#print axioms ordowski_two_scale_height

end Ordowski224.Scales
