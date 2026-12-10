import Ordowski224CountDensity

set_option autoImplicit false

namespace Ordowski224

/-- A witnessed sign alignment on either of the two consecutive square counts. -/
structure CountAlignment (n A : ℕ) where
  predSide : Bool
  d : ℕ
  u : ℕ
  t : ℕ
  sign : ℤ
  dpos : 0 < d
  upos : 0 < u
  tpos : 0 < t
  signCases : sign = 1 ∨ sign = -1
  side_eq : (if predSide then A-1 else A) = d*u
  sidePrime : IsPrimePow (if predSide then A-1 else A)
  uCases : u = 1 ∨ (u = 2 ∧ ∃ e, (if predSide then A-1 else A) = 2^e)
  n_eq : (n:ℤ) = (d:ℤ)*(t:ℤ)+sign
  polynomial_pos : 0 < (t:ℤ)*((t:ℤ)+(if predSide then -1 else 1)*2*sign*(u:ℤ))
  other_dvd : (if predSide then (A:ℤ) else (A:ℤ)-1) ∣
    (t:ℤ)*((t:ℤ)+(if predSide then -1 else 1)*2*sign*(u:ℤ))

theorem exists_count_alignment {n A : ℕ} (hn : Odd n) (hA : 4 ≤ A)
    (hnA : 2*(A:ℤ)-1 < n) (hpow : IsPrimePow A ∨ IsPrimePow (A-1))
    (h : A*(A-1) ∣ n^2-1) : Nonempty (CountAlignment n A) := by
  have hn1 : 1 ≤ n := by omega
  have nsplit : (n-1)*(n+1) = n^2-1 := by
    have hh : (n:ℤ)-1 ≥ 0 := by omega
    have hs : 1 ≤ n^2 := by nlinarith
    apply Int.natCast_inj.mp
    push_cast [Nat.cast_sub hn1,Nat.cast_sub hs]
    ring
  have h1 : A ∣ (n-1)*(n+1) := by rw [nsplit]; exact (dvd_mul_right _ _).trans h
  have h2 : A-1 ∣ (n-1)*(n+1) := by rw [nsplit]; exact (dvd_mul_left _ _).trans h
  have hNcast : ((n^2-1:ℕ):ℤ) = (n:ℤ)^2-1 := by
    have hs : 1 ≤ n^2 := by nlinarith
    push_cast [Nat.cast_sub hs]
    rfl
  have hAcast : ((A-1:ℕ):ℤ) = (A:ℤ)-1 := Nat.cast_sub (by omega)
  have h1Z : (A:ℤ) ∣ (n:ℤ)^2-1 := by
    rw [← hNcast]
    exact_mod_cast (nsplit ▸ h1)
  have h2Z : (A:ℤ)-1 ∣ (n:ℤ)^2-1 := by
    rw [← hNcast,← hAcast]
    exact_mod_cast (nsplit ▸ h2)
  obtain ⟨predSide,hP,hD⟩ : ∃ predSide : Bool,
      IsPrimePow (if predSide then A-1 else A) ∧
      (if predSide then A-1 else A) ∣ (n-1)*(n+1) := by
    rcases hpow with ha|hb
    · exact ⟨false,ha,h1⟩
    · exact ⟨true,hb,h2⟩
  obtain ⟨d,u,hd,he,hu,hsign⟩ := aligned_prime_power hn hP hD
  have hu0 : 0 < u := by rcases hu with h'|⟨h',_⟩ <;> omega
  obtain ⟨t,s,hs,hN⟩ : ∃ (t:ℕ) (s:ℤ), (s=1 ∨ s= -1) ∧ (n:ℤ) = (d:ℤ)*t+s := by
    rcases hsign with hsign|hsign
    · obtain ⟨t,ht⟩ := hsign
      have h' := congrArg (fun z : ℕ => (z:ℤ)) ht
      push_cast [Nat.cast_sub hn1] at h'
      exact ⟨t,1,Or.inl rfl,by linarith only [h']⟩
    · obtain ⟨t,ht⟩ := hsign
      have h' := congrArg (fun z : ℕ => (z:ℤ)) ht
      push_cast at h'
      exact ⟨t,-1,Or.inr rfl,by linarith only [h']⟩
  have ht0 : 0 < t := by
    by_contra! h
    have hh : t = 0 := by omega
    rw [hh] at hN
    rcases hs with h'|h' <;> omega
  have hs2 : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  refine ⟨⟨predSide,d,u,t,s,hd,hu0,ht0,hs,he,hP,hu,hN,?_,?_⟩⟩
  · have hdZ : (0:ℤ) < d := by exact_mod_cast hd
    have htZ : (0:ℤ) < t := by exact_mod_cast ht0
    have huZ : (0:ℤ) < u := by exact_mod_cast hu0
    apply mul_pos htZ
    cases predSide
    · simp only [Bool.false_eq_true,ite_false,one_mul] at he ⊢
      have hE : (A:ℤ) = (d:ℤ)*u := by exact_mod_cast he
      rcases hs with rfl|rfl
      · positivity
      · have hh : (d:ℤ)*(2*u) < (d:ℤ)*t := by nlinarith only [hnA,hN,hE]
        have hlt := lt_of_mul_lt_mul_left hh hdZ.le
        linarith
    · simp only [ite_true] at he ⊢
      have hE : (A:ℤ)-1 = (d:ℤ)*u := by rw [←hAcast]; exact_mod_cast he
      rcases hs with rfl|rfl
      · have hh : (d:ℤ)*(2*u) < (d:ℤ)*t := by nlinarith only [hnA,hN,hE]
        have hlt := lt_of_mul_lt_mul_left hh hdZ.le
        linarith
      · have hh : (t:ℤ)+2*u > 0 := by positivity
        linarith
  · cases predSide
    · simp only [Bool.false_eq_true,ite_false,one_mul] at he ⊢
      exact aligned_count_polynomial hN (by exact_mod_cast he) hs2 h2Z
    · simp only [ite_true] at he ⊢
      have hE : (A:ℤ)-1 = (d:ℤ)*u := by rw [←hAcast]; exact_mod_cast he
      convert aligned_predecessor_polynomial hN hE hs2 h1Z using 1
      ring

private theorem parameter_mul_bound {n A : ℕ} (hA : 1 ≤ A) (x : CountAlignment n A) :
    (x.t:ℚ)*((A:ℚ)-1) ≤ (x.u:ℚ)*((n:ℚ)+1) := by
  have hs : (-1:ℚ) ≤ (x.sign:ℚ) := by
    rcases x.signCases with hh|hh <;> simp [hh]
  have hN := congrArg (fun z : ℤ => (z:ℚ)) x.n_eq
  push_cast at hN
  have ht0 : (0:ℚ) ≤ x.t := by positivity
  have hD : (A:ℚ)-1 ≤ (x.d:ℚ)*x.u := by
    by_cases b : x.predSide
    · have h := x.side_eq
      simp only [b,ite_true] at h
      have hh := congrArg (fun z : ℕ => (z:ℚ)) h
      push_cast [Nat.cast_sub hA] at hh
      exact hh.le
    · have h := x.side_eq
      simp [b] at h
      have hh : (A:ℚ) = (x.d:ℚ)*x.u := by exact_mod_cast h
      linarith
  calc
    _ ≤ (x.t:ℚ)*((x.d:ℚ)*x.u) := mul_le_mul_of_nonneg_left hD ht0
    _ = (x.u:ℚ)*((n:ℚ)-(x.sign:ℚ)) := by rw [hN]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem parameter_bound_218 {n A : ℕ} (hA : 4 ≤ A) (hN : n ≤ 81*A)
    (x : CountAlignment n A) : x.t ≤ 218 := by
  have hu : (x.u:ℚ) ≤ 2 := by rcases x.uCases with h|⟨h,_⟩ <;> norm_num [h]
  have hAq : (4:ℚ) ≤ A := by exact_mod_cast hA
  have Hn : (n:ℚ) ≤ 81*A := by exact_mod_cast hN
  have h1 : (n:ℚ)+1 ≤ 109*((A:ℚ)-1) := by linarith
  have h2 := parameter_mul_bound (by omega : 1 ≤ A) x
  have h3 := mul_le_mul hu h1 (by positivity : (0:ℚ) ≤ n+1) (by norm_num : (0:ℚ) ≤ 2)
  have h4 : (x.t:ℚ) ≤ 218 := by
    apply le_of_mul_le_mul_right ?_ (show (0:ℚ) < A-1 by linarith)
    nlinarith only [h2.trans h3]
  exact_mod_cast h4

private theorem estimate_parameter {n A : ℕ} (hA : 1008 ≤ A) (hnA : A ≤ n)
    (x : CountAlignment n A)
    (hWeak : (n:ℚ)^2/(A:ℚ)^3 ≤ 1/3)
    (hStrong : x.u = 2 → (n:ℚ)^2/(A:ℚ)^3 ≤ 1/6) :
    (x.t:ℚ)^2+2*(x.u:ℚ)*x.t < (A:ℚ)-1 := by
  let X := (n:ℚ)/(A:ℚ)
  let Y := ((n:ℚ)+1)/((A:ℚ)-1)
  have h1008 : (1008:ℚ) ≤ A := by exact_mod_cast hA
  have hnAq : (A:ℚ) ≤ n := by exact_mod_cast hnA
  have hA0 : (0:ℚ)<A := by linarith
  have hA1 : (0:ℚ)<A-1 := by linarith
  have hn0 : (0:ℚ) ≤ n := by positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have ht : (x.t:ℚ) ≤ (x.u:ℚ)*Y := by
    dsimp [Y]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hA1).mpr (parameter_mul_bound (by omega) x)
  have hscale : Y ≤ (33/32)*X := by
    dsimp [Y,X]
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hA1 hA0).mpr
    have hh := mul_le_mul_of_nonneg_right (show (32:ℚ) ≤ A-33 by linarith) hn0
    nlinarith only [hh,hnAq]
  have hsquare (b : ℚ) (hb : (n:ℚ)^2/(A:ℚ)^3 ≤ b) : X^2 ≤ b*(A:ℚ) := by
    have hh := (div_le_iff₀ (show (0:ℚ) < (A:ℚ)^3 by positivity)).mp hb
    dsimp [X]; rw [div_pow]
    apply (div_le_iff₀ (show (0:ℚ)<(A:ℚ)^2 by positivity)).mpr
    nlinarith only [hh]
  have hScale2 := pow_le_pow_left₀ hY hscale 2
  rw [mul_pow] at hScale2
  rcases x.uCases with hu|⟨hu,_⟩
  · have hY2 : Y^2 ≤ (A:ℚ)/2 := by
      have hX2 := hsquare (1/3) hWeak
      nlinarith only [hScale2,hX2,h1008]
    have hYl : Y ≤ (A:ℚ)/32 := by
      have he : (A:ℚ)/2 ≤ ((A:ℚ)/32)^2 := by
        nlinarith only [mul_nonneg (show (0:ℚ) ≤ A-512 by linarith) hA0.le]
      exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity : (0:ℚ) ≤ A/32) (hY2.trans he)
    norm_num [hu] at ht ⊢
    have hql := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ x.t) ht 2
    nlinarith only [hql,ht,hYl,hY2,h1008]
  · have hY2 : Y^2 ≤ (A:ℚ)/5 := by
      have hX2 := hsquare (1/6) (hStrong hu)
      nlinarith only [hScale2,hX2,h1008]
    have hYl : Y ≤ (A:ℚ)/60 := by
      have he : (A:ℚ)/5 ≤ ((A:ℚ)/60)^2 := by
        nlinarith only [mul_nonneg (show (0:ℚ) ≤ A-720 by linarith) hA0.le]
      exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity : (0:ℚ) ≤ A/60) (hY2.trans he)
    norm_num [hu] at ht ⊢
    have hql := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ x.t) ht 2
    rw [mul_pow] at hql
    nlinarith only [hql,ht,hYl,hY2,h1008]

theorem no_large_count_alignment {n A : ℕ} (hA : 1008 ≤ A) (hnA : A ≤ n)
    (x : CountAlignment n A) (hWeak : (n:ℚ)^2/(A:ℚ)^3 ≤ 1/3)
    (hStrong : x.u = 2 → (n:ℚ)^2/(A:ℚ)^3 ≤ 1/6) : False := by
  have hbound := estimate_parameter hA hnA x hWeak hStrong
  have hBoundZ : (x.t:ℤ)^2+2*(x.u:ℤ)*x.t < (A:ℤ)-1 := by exact_mod_cast hbound
  have hs := x.signCases
  have hle : (x.t:ℤ)*((x.t:ℤ)+(if x.predSide then -1 else 1)*2*x.sign*(x.u:ℤ)) ≤
      (x.t:ℤ)^2+2*(x.u:ℤ)*x.t := by
    have hmul : 0 ≤ (x.t:ℤ)*(x.u:ℤ) := by positivity
    rcases hs with hs|hs <;> cases x.predSide <;> simp [hs] <;> nlinarith
  have hd := Int.le_of_dvd x.polynomial_pos x.other_dvd
  by_cases hb : x.predSide = true <;> simp [hb] at hd hle <;> linarith [hle.trans_lt hBoundZ]

private theorem alignment_even_side {n A : ℕ} (x : CountAlignment n A) (hA : 4 ≤ A)
    (hu : x.u = 2) : Odd A ∨ ¬3 ∣ A := by
  obtain ⟨j,hj⟩ := x.uCases.resolve_left (by omega) |>.2
  by_cases b : x.predSide
  · simp only [b,ite_true] at hj
    have h : j ≠ 0 := by intro h'; simp [h'] at hj; omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    exact Or.inl ⟨2^t, by rw [pow_succ] at hj; omega⟩
  · simp [b] at hj
    apply Or.inr
    rw [hj]
    intro h
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

theorem many_primes_no_prime_power_counts {n : ℕ} (hn : n ≠ 0) (ho : Odd n)
    (hS : 5 ≤ n.primeFactors.card)
    (hp : IsPrimePow (residueCount n) ∨ IsPrimePow (residueCount n-1)) :
    ¬ (residueCount n*(residueCount n-1) ∣ n^2-1) := by
  intro h
  obtain ⟨hA,hWeak,hSpecial⟩ := many_prime_count_density hn ho hS
  have hA4 : 4 ≤ residueCount n := by exact_mod_cast (show (4:ℚ) ≤ residueCount n by linarith)
  have hAQ : (0:ℚ) < residueCount n := by linarith
  have hR := (odd_count_ratio hn ho).1
  have hB := (show (2:ℚ) ≤ (3/2:ℚ)^5 by norm_num).trans
    ((pow_le_pow_right₀ (by norm_num) hS).trans hR)
  have hN : (2:ℚ)*residueCount n ≤ n := (le_div_iff₀ hAQ).mp hB
  have hnA : (2:ℤ)*(residueCount n:ℤ)-1 < n := by
    have hh : (2:ℤ)*(residueCount n:ℤ) ≤ n := by exact_mod_cast hN
    omega
  obtain ⟨alignment⟩ := exists_count_alignment ho hA4 hnA hp h
  exact no_large_count_alignment (by exact_mod_cast hA)
    (by exact_mod_cast (show (residueCount n:ℚ) ≤ n by linarith)) alignment hWeak
    (fun hu => hSpecial (alignment_even_side alignment hA4 hu))

#print axioms exists_count_alignment
#print axioms parameter_bound_218
#print axioms many_primes_no_prime_power_counts

end Ordowski224
