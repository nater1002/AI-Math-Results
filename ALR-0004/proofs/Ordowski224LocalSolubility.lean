import Ordowski224PrimePower
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorization.Induction

set_option autoImplicit false

namespace Ordowski224

/-- A quadratic with a unit linear coefficient and a quadratic coefficient
divisible by the base lifts at every power of that base. -/
theorem lift_quadratic_linear {p A B C : ℤ} (hA : p ∣ A) (hB : p ∣ 1-B) (j : ℕ) :
    ∃ x : ℤ, p^j ∣ A*x^2+B*x+C := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨x,t,ht⟩ := ih
    refine ⟨x-p^j*t,?_⟩
    have he : A*(x-p^j*t)^2+B*(x-p^j*t)+C =
        p^j*(t*(1-B)-A*t*(2*x-p^j*t)) := by
      linear_combination ht
    rw [he,pow_succ]
    apply mul_dvd_mul_left
    exact dvd_sub (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hA _) _)

def residueEquation (n b : ℤ) : ℤ := n^2-1-1786*b*(b-1)

theorem anchor_lifts_two (j : ℕ) : ∃ B : ℤ, (2:ℤ)^j ∣ residueEquation 243 (92*B) := by
  obtain ⟨x,hx⟩ := lift_quadratic_linear
    (p := 2) (A := -1889588) (B := 20539) (C := 7381) (by decide) (by decide) j
  refine ⟨x,?_⟩
  have he : residueEquation 243 (92*x) = 8*(-1889588*x^2+20539*x+7381) := by
    unfold residueEquation
    ring
  rw [he]
  exact dvd_mul_of_dvd_right hx 8

theorem anchor_lifts_three (j : ℕ) : ∃ B : ℤ, (3:ℤ)^j ∣ residueEquation 243 (92*B) := by
  obtain ⟨x,hx⟩ := lift_quadratic_linear
    (p := 3) (A := 45350112) (B := 23496616) (C := 3043248) (by decide) (by decide) j
  refine ⟨7+27*x,?_⟩
  have he : residueEquation 243 (92*(7+27*x)) =
      -243*(45350112*x^2+23496616*x+3043248) := by
    unfold residueEquation
    ring
  rw [he]
  exact dvd_mul_of_dvd_right hx (-243)

private theorem odd_prime_count_mul_two {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    2*residueCount p = p+1 := by
  rw [residueCount_odd_prime hp ho]
  obtain ⟨x,hx⟩ := ho
  omega

theorem first_power_count_mod {p a M : ℕ} (hp : p.Prime) (ho : Odd p)
    (ha : Odd a) (h : p ≡ a [MOD 2*M]) :
    residueCount p ≡ (a+1)/2 [MOD M] := by
  have hm := h.add_right 1
  rw [← odd_prime_count_mul_two hp ho,
      show a+1 = 2*((a+1)/2) by obtain ⟨x,hx⟩ := ha; omega] at hm
  exact hm.mul_left_cancel' (by decide)

theorem even_power_at_minus_one {p M v : ℕ} [NeZero M]
    (hp : p.Prime) (hv : p+1 = 2*M*v) (h : ℕ) :
    (p:ZMod M)^(2*h) = 1 ∧ (residueCount (p^(2*h)):ZMod M) = 1+(h:ZMod M) := by
  have heven : p+1 = 2*(M*v) := by rw [hv,mul_assoc]
  have hp2 : p ≠ 2 := by omega
  have hpOdd := hp.odd_of_ne_two hp2
  have hpZ : (p:ZMod M) = -1 := by
    have he := congrArg (fun x : ℕ => (x:ZMod M)) hv
    push_cast at he
    simp at he
    exact eq_neg_iff_add_eq_zero.mpr he
  have half : ((p-1)/2)+1 = M*v := by omega
  have hhalf : (((p-1)/2:ℕ):ZMod M) = -1 := by
    have he := congrArg (fun x : ℕ => (x:ZMod M)) half
    push_cast at he
    simp at he
    exact eq_neg_iff_add_eq_zero.mpr he
  have hpSq : (p:ZMod M)^2 = 1 := by rw [hpZ]; ring
  constructor
  · rw [pow_mul,hpSq,one_pow]
  · induction h with
    | zero =>
      have hA : residueCount 1 = 1 := by decide +kernel
      simp [hA]
    | succ h ih =>
      rw [show 2*(h+1) = 2*h+2 by omega,residueCount_prime_power_step hp hp2]
      have hdiv : p^(2*h+1)*(p-1)/2 = p^(2*h+1)*((p-1)/2) := by
        obtain ⟨x,hx⟩ := hpOdd
        have he : p-1 = 2*x := by omega
        rw [he,show p^(2*h+1)*(2*x)=2*(p^(2*h+1)*x) by ring]
        simp
      rw [hdiv]
      push_cast
      rw [ih,hhalf,pow_succ,pow_mul,hpSq,one_pow,hpZ]
      ring


private theorem coprime_of_congr {a b m : ℤ} (h : a ≡ b [ZMOD m])
    (hb : IsCoprime b m) : IsCoprime a m := by
  obtain ⟨u,v,hu⟩ := hb
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨u,v+u*t,?_⟩
  linear_combination hu-u*ht

private theorem residueEquation_congr {n n' b b' m : ℤ} (hn : n ≡ n' [ZMOD m])
    (hb : b ≡ b' [ZMOD m]) :
    residueEquation n b ≡ residueEquation n' b' [ZMOD m] := by
  unfold residueEquation
  exact ((hn.pow 2).sub Int.ModEq.rfl).sub
    ((Int.ModEq.rfl.mul hb).mul (hb.sub Int.ModEq.rfl))

private theorem integer_crt {m n : ℕ} (h : m.Coprime n) (a b : ℤ) :
    ∃ c : ℤ, c ≡ a [ZMOD m] ∧ c ≡ b [ZMOD n] := by
  obtain ⟨u,v,hu⟩ := h.isCoprime
  refine ⟨v*n*a+u*m*b,Int.modEq_iff_dvd.mpr ?_,Int.modEq_iff_dvd.mpr ?_⟩
  · refine ⟨u*(a-b),?_⟩
    linear_combination -a*hu
  · refine ⟨v*(b-a),?_⟩
    linear_combination -b*hu

private def AnchorTarget (M : ℕ) : Prop :=
  ∃ C B : ℤ, IsCoprime C (M:ℤ) ∧ IsCoprime (2*C-1) (M:ℤ) ∧
    (M:ℤ) ∣ residueEquation (243*(2*C-1)) (92*B)

private theorem anchor_target_prime_power (p j : ℕ) (hp : p.Prime) :
    AnchorTarget (p^j) := by
  let m := (p:ℤ)^j
  change ∃ C B : ℤ, IsCoprime C ((p^j:ℕ):ℤ) ∧
    IsCoprime (2*C-1) ((p^j:ℕ):ℤ) ∧ ((p^j:ℕ):ℤ) ∣ _
  rw [Nat.cast_pow]
  change ∃ C B : ℤ, IsCoprime C m ∧ IsCoprime (2*C-1) m ∧ m ∣ _
  by_cases h2 : p = 2
  · subst p
    obtain ⟨B,h⟩ := anchor_lifts_two j
    exact ⟨1,B,isCoprime_one_left,by simpa using (isCoprime_one_left : IsCoprime (1:ℤ) m),
      by norm_num at h ⊢; exact h⟩
  by_cases h3 : p = 3
  · subst p
    obtain ⟨B,h⟩ := anchor_lifts_three j
    exact ⟨1,B,isCoprime_one_left,by simpa using (isCoprime_one_left : IsCoprime (1:ℤ) m),
      by norm_num at h ⊢; exact h⟩
  have hf {q : ℕ} (hq : q.Prime) (hnq : p ≠ q) : IsCoprime (q:ℤ) m := by
    have hnat := ((Nat.coprime_primes hp hq).mpr hnq).symm.pow_right j
    have hInt := hnat.isCoprime
    push_cast at hInt
    exact hInt
  have h3pow : IsCoprime ((3:ℤ)^5) m := (hf (by decide) h3).pow_left
  have hg : IsCoprime (486:ℤ) m := by
    convert (hf (by decide) h2).mul_left h3pow using 1; norm_num
  obtain ⟨u,v,hu⟩ := hg
  have huUnit : IsCoprime u m := ⟨486,v,by linarith only [hu]⟩
  have h61 : IsCoprime (244:ℤ) m ∨ IsCoprime (242:ℤ) m := by
    by_cases h : p = 61
    · have h11 : p ≠ 11 := by omega
      have h11sq : IsCoprime ((11:ℤ)^2) m := (hf (by decide) h11).pow_left
      right
      convert (hf (by decide) h2).mul_left h11sq using 1; norm_num
    · left
      have h2sq : IsCoprime ((2:ℤ)^2) m := (hf (by decide) h2).pow_left
      convert h2sq.mul_left (hf (by decide) h) using 1; norm_num
  rcases h61 with h|h
  · have hk : 243*(2*(244*u)-1) ≡ 1 [ZMOD m] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨244*v,?_⟩
      linear_combination -244*hu
    have hcop := (coprime_of_congr hk isCoprime_one_left).of_mul_left_right
    have hs := ((hk.pow 2).sub (Int.ModEq.refl 1)).symm
    exact ⟨244*u,0,h.mul_left huUnit,hcop,by
      simpa [residueEquation] using Int.modEq_iff_dvd.mp hs⟩
  · have hk : 243*(2*(242*u)-1) ≡ -1 [ZMOD m] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨242*v,?_⟩
      linear_combination -242*hu
    have hneg : IsCoprime (-1:ℤ) m := ⟨-1,0,by ring⟩
    have hcop := (coprime_of_congr hk hneg).of_mul_left_right
    have hs := ((hk.pow 2).sub (Int.ModEq.refl 1)).symm
    exact ⟨242*u,0,h.mul_left huUnit,hcop,by
      simpa [residueEquation] using Int.modEq_iff_dvd.mp hs⟩

private theorem anchor_target_mul {m n : ℕ} (h : m.Coprime n)
    (hm : AnchorTarget m) (hn : AnchorTarget n) : AnchorTarget (m*n) := by
  obtain ⟨c1,b1,hc1,ha1,hf1⟩ := hm
  obtain ⟨c2,b2,hc2,ha2,hf2⟩ := hn
  obtain ⟨c,hcm,hcn⟩ := integer_crt h c1 c2
  obtain ⟨b,hbm,hbn⟩ := integer_crt h b1 b2
  have ham : 2*c-1 ≡ 2*c1-1 [ZMOD m] := (Int.ModEq.rfl.mul hcm).sub Int.ModEq.rfl
  have han : 2*c-1 ≡ 2*c2-1 [ZMOD n] := (Int.ModEq.rfl.mul hcn).sub Int.ModEq.rfl
  have hmF := Int.modEq_zero_iff_dvd.mp
    ((residueEquation_congr ((Int.ModEq.refl 243).mul ham) ((Int.ModEq.refl 92).mul hbm)).trans
      (Int.modEq_zero_iff_dvd.mpr hf1))
  have hnF := Int.modEq_zero_iff_dvd.mp
    ((residueEquation_congr ((Int.ModEq.refl 243).mul han) ((Int.ModEq.refl 92).mul hbn)).trans
      (Int.modEq_zero_iff_dvd.mpr hf2))
  refine ⟨c,b,?_,?_,?_⟩
  · simpa only [Nat.cast_mul] using (coprime_of_congr hcm hc1).mul_right (coprime_of_congr hcn hc2)
  · simpa only [Nat.cast_mul] using (coprime_of_congr ham ha1).mul_right (coprime_of_congr han ha2)
  · simpa using h.isCoprime.mul_dvd hmF hnF

theorem anchor_target_exists {M : ℕ} (hM : 0 < M) :
    ∃ C B : ℤ, IsCoprime C (M:ℤ) ∧ IsCoprime (2*C-1) (M:ℤ) ∧
      (M:ℤ) ∣ residueEquation (243*(2*C-1)) (92*B) := by
  change AnchorTarget M
  induction M using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p j hp => exact anchor_target_prime_power p j hp
  | coprime m n hm hn h ihm ihn =>
    exact anchor_target_mul h (ihm (by omega)) (ihn (by omega))


def LocalEquation (M n : ℕ) : Prop :=
  (M:ℤ) ∣ residueEquation (n:ℤ) (residueCount n:ℤ)

private theorem odd_prime_count_congr {q M : ℕ} {C : ℤ} (hq : q.Prime) (hodd : Odd q)
    (h : (q:ℤ) ≡ 2*C-1 [ZMOD ((2*M:ℕ):ℤ)]) :
    (residueCount q:ℤ) ≡ C [ZMOD M] := by
  apply Int.ModEq.mul_left_cancel' (by decide : (2:ℤ) ≠ 0)
  have hh := h.add_right 1
  push_cast at hh
  rw [show (q:ℤ)+1 = 2*(residueCount q:ℤ) by
    exact_mod_cast (odd_prime_count_mul_two hq hodd).symm,
    show 2*C-1+1 = 2*C by ring] at hh
  exact hh

private theorem odd_of_prime_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : Odd p :=
  hp.odd_of_ne_two (by omega)

private theorem residueCount_243 : residueCount 243 = 92 := by
  have h := residueCount_odd_prime_power (p := 3) (by decide) (by decide) 5
  norm_num [show ¬ Even (5:ℕ) by decide] at h
  omega

private theorem coprime_larger_prime {n p : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hlt : n < p) : n.Coprime p := by
  rw [Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd hp]
  exact fun hd => (Nat.le_of_dvd hn hd).not_gt hlt

/-- Realize the local solution with one first-power prime and one even power.
The repeated prime can be chosen on either side of the first-power prime. -/
theorem quotient1786_three_prime_witness {M : ℕ} (hM : 0 < M) (L : ℕ) (repeatLast : Bool) :
    ∃ q r h : ℕ, q.Prime ∧ r.Prime ∧ 0 < h ∧ max L 3 < q ∧ max L 3 < r ∧
      (if repeatLast then q < r else r < q) ∧ LocalEquation M (243*q*r^(2*h)) := by
  obtain ⟨C,B,hC,hD,hR⟩ := anchor_target_exists hM
  let _ : NeZero M := ⟨hM.ne'⟩
  have hMM : 2*M ≠ 0 := by positivity
  have hq2 : IsCoprime (2*C-1) (2:ℤ) := ⟨-1,C,by ring⟩
  have hqClass : IsCoprime (2*C-1) ((2*M:ℕ):ℤ) := by push_cast; exact hq2.mul_right hD
  have hrClass : IsCoprime (-1:ℤ) ((2*M:ℕ):ℤ) := ⟨-1,0,by ring⟩
  have hprimes : ∃ q r, q.Prime ∧ r.Prime ∧ max L 3 < q ∧ max L 3 < r ∧
    (if repeatLast then q < r else r < q) ∧
    ((q:ℤ) ≡ 2*C-1 [ZMOD ((2*M:ℕ):ℤ)]) ∧ ((r:ℤ) ≡ -1 [ZMOD ((2*M:ℕ):ℤ)]) := by
    cases repeatLast
    · obtain ⟨r,hrL,hr,hrC⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max L 3) hMM hrClass
      obtain ⟨q,hqr,hq,hqC⟩ := Nat.forall_exists_prime_gt_and_zmodEq r hMM hqClass
      exact ⟨q,r,hq,hr,hrL.trans hqr,hrL,hqr,hqC,hrC⟩
    · obtain ⟨q,hqL,hq,hqC⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max L 3) hMM hqClass
      obtain ⟨r,hqr,hr,hrC⟩ := Nat.forall_exists_prime_gt_and_zmodEq q hMM hrClass
      exact ⟨q,r,hq,hr,hqL,hqL.trans hqr,hqr,hqC,hrC⟩
  obtain ⟨q,r,hq,hr,hqL,hrL,hqr,hqC,hrC⟩ := hprimes
  have hq3 : 3 < q := (le_max_right L 3).trans_lt hqL
  have hr3 : 3 < r := (le_max_right L 3).trans_lt hrL
  have hnqr : q ≠ r := by cases repeatLast <;> simp_all [ne_of_gt,ne_of_lt]
  obtain ⟨U,V,hUV⟩ := hC
  let h := ((U*B-1:ℤ):ZMod M).val+M
  have hh : 0 < h := by dsimp [h]; omega
  have hcast : (h:ZMod M) = (U:ZMod M)*(B:ZMod M)-1 := by
    simp [h]
  refine ⟨q,r,h,hq,hr,hh,hqL,hrL,hqr,?_⟩
  have hqM : (q:ℤ) ≡ 2*C-1 [ZMOD M] :=
    Int.ModEq.of_mul_left 2 (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hqC)
  have hcountq := odd_prime_count_congr hq (odd_of_prime_gt_three hq hq3) hqC
  have hRplus : ((2*M:ℕ):ℤ) ∣ (r:ℤ)+1 := by
    have hh' := hrC.symm.dvd
    simpa using hh'
  have hRnat : 2*M ∣ r+1 := by exact_mod_cast hRplus
  obtain ⟨v,hv⟩ := hRnat
  obtain ⟨hrVal,hrCount⟩ := even_power_at_minus_one hr hv h
  have hqR : (q:ZMod M) = 2*(C:ZMod M)-1 := by
    have h' := (ZMod.intCast_eq_intCast_iff _ _ M).mpr hqM
    simpa using h'
  have hCq : (residueCount q:ZMod M) = (C:ZMod M) := by
    have h' := (ZMod.intCast_eq_intCast_iff _ _ M).mpr hcountq
    simpa using h'
  have hUC : (C:ZMod M)*(U:ZMod M) = 1 := by
    have h' := congrArg (fun x : ℤ => (x:ZMod M)) hUV
    push_cast at h'
    simpa [mul_comm] using h'
  let _ : NeZero 243 := ⟨by decide⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : NeZero (r^(2*h)) := ⟨pow_ne_zero _ hr.ne_zero⟩
  have h243q : Nat.Coprime 243 q := by
    change (3^5).Coprime q
    exact ((Nat.coprime_primes (by decide) hq).mpr (by omega)).pow_left _
  have h243r : Nat.Coprime 243 r := by
    change (3^5).Coprime r
    exact ((Nat.coprime_primes (by decide) hr).mpr (by omega)).pow_left _
  have hqr' := (Nat.coprime_primes hq hr).mpr hnqr
  have hqrpow := (h243r.mul_left hqr').pow_right (2*h)
  have hA : (residueCount (243*q*r^(2*h)):ZMod M) = 92*(B:ZMod M) := by
    rw [residueCount_mul hqrpow,residueCount_mul h243q,residueCount_243]
    push_cast
    rw [hCq,hrCount,hcast]
    calc
      _ = 92*((C:ZMod M)*(U:ZMod M))*B := by ring
      _ = _ := by rw [hUC,mul_one]
  have hn : ((243*q*r^(2*h):ℕ):ZMod M) = 243*(2*(C:ZMod M)-1) := by
    push_cast
    rw [hqR,hrVal,mul_one]
  change (M:ℤ) ∣ residueEquation _ _
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hR
  unfold residueEquation at h' ⊢
  push_cast at h'
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,Int.cast_one]
  rw [hn,hA]
  exact h'


private def WitnessProperties (L M rank n : ℕ) : Prop :=
  0 < n ∧ n.primeFactors.card = rank ∧ 243 ∣ n ∧ ¬ 729 ∣ n ∧
    (∀ p ∈ n.primeFactors, p = 3 ∨ L < p) ∧ LocalEquation M n

private theorem identity_extension {M L rank n : ℕ} (hM : 0 < M)
    (hn : WitnessProperties L M rank n) :
    ∃ q : ℕ, q.Prime ∧ max n L < q ∧ WitnessProperties L M (rank+1) (n*q) := by
  obtain ⟨hn0,hncard,hdvd,hndvd,hlarge,hEq⟩ := hn
  obtain ⟨q,hqmax,hq,hq1⟩ := Nat.forall_exists_prime_gt_and_modEq (max (max n L) 3)
    (show 2*M ≠ 0 by positivity) (show (1:ℕ).Coprime (2*M) by simp)
  have hq3 : 3 < q := (le_max_right _ _).trans_lt hqmax
  have hqn : max n L < q := (le_max_left _ _).trans_lt hqmax
  have hcop := coprime_larger_prime hq hn0 ((le_max_left _ _).trans_lt hqn)
  have h3cop : (729:ℕ).Coprime q := by
    change (3^6).Coprime q
    exact ((Nat.coprime_primes (by decide) hq).mpr (by omega)).pow_left _
  have hqM : q ≡ 1 [MOD M] := hq1.of_dvd (dvd_mul_left _ _)
  have hqA : residueCount q ≡ 1 [MOD M] := by
    simpa using first_power_count_mod hq (odd_of_prime_gt_three hq hq3) (by decide : Odd 1) hq1
  let _ : NeZero n := ⟨hn0.ne'⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  refine ⟨q,hq,hqn,mul_pos hn0 hq.pos, ?_,hdvd.trans (dvd_mul_right _ _),?_,?_,?_⟩
  · rw [hcop.primeFactors_mul,Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      hq.primeFactors,Finset.card_singleton,hncard]
  · exact fun h => hndvd (h3cop.dvd_of_dvd_mul_right h)
  · intro f hf
    rw [hcop.primeFactors_mul,Finset.mem_union,hq.primeFactors,Finset.mem_singleton] at hf
    rcases hf with hf|rfl
    · exact hlarge f hf
    · exact Or.inr ((le_max_right _ _).trans_lt hqn)
  · have hqZ : (q:ℤ) ≡ 1 [ZMOD M] := by exact_mod_cast hqM
    have hqAZ : (residueCount q:ℤ) ≡ 1 [ZMOD M] := by exact_mod_cast hqA
    have h1 : ((n*q:ℕ):ℤ) ≡ n [ZMOD M] := by
      simpa using (Int.ModEq.refl (n:ℤ)).mul hqZ
    have h2 : (residueCount (n*q):ℤ) ≡ residueCount n [ZMOD M] := by
      rw [residueCount_mul hcop]
      simpa using (Int.ModEq.refl (residueCount n:ℤ)).mul hqAZ
    exact Int.modEq_zero_iff_dvd.mp
      ((residueEquation_congr h1 h2).trans (Int.modEq_zero_iff_dvd.mpr hEq))

/-- Every fixed modulus admits witnesses with exactly the prescribed number
of distinct primes (at least three), exponent five at 3, and all remaining
prime factors above any prescribed bound. -/
theorem quotient1786_local_witness {M : ℕ} (hM : 0 < M) (L t : ℕ) :
    ∃ n : ℕ, 0 < n ∧ n.primeFactors.card = 3+t ∧ 243 ∣ n ∧ ¬ 729 ∣ n ∧
      (∀ p ∈ n.primeFactors, p = 3 ∨ L < p) ∧
      (M:ℤ) ∣ residueEquation (n:ℤ) (residueCount n:ℤ) := by
  change ∃ n, WitnessProperties L M (3+t) n
  induction t with
  | zero =>
    obtain ⟨q,r,h,hq,hr,hh,hqL,hrL,hqr,hEq⟩ :=
      quotient1786_three_prime_witness hM L true
    have hq3 : 3 < q := (le_max_right _ _).trans_lt hqL
    have hr3 : 3 < r := (le_max_right _ _).trans_lt hrL
    have hrpow : 0 < r^(2*h) := pow_pos hr.pos _
    have hqr' : q < r := hqr
    have hcq : Nat.Coprime 3 q := (Nat.coprime_primes (by decide) hq).mpr (by omega)
    have hcr : Nat.Coprime 3 r := (Nat.coprime_primes (by decide) hr).mpr (by omega)
    have hcc : Nat.Coprime 243 q := hcq.pow_left 5
    have hcc' : Nat.Coprime (243*q) (r^(2*h)) :=
      ((hcr.pow_left 5).mul_left ((Nat.coprime_primes hq hr).mpr hqr'.ne)).pow_right _
    have hFactors : (243*q*r^(2*h)).primeFactors = {3,q,r} := by
      rw [hcc'.primeFactors_mul,hcc.primeFactors_mul,hq.primeFactors,Nat.primeFactors_prime_pow (by omega) hr]
      have h243 : (243:ℕ).primeFactors = {3} :=
        Nat.primeFactors_prime_pow (show 5 ≠ 0 by decide) Nat.prime_three
      rw [h243]
      ext a
      simp
    refine ⟨_,mul_pos (mul_pos (by decide) hq.pos) hrpow,?_,(dvd_mul_right 243 q).trans (dvd_mul_right _ _),?_,?_,hEq⟩
    · rw [hFactors]
      simp [Finset.card_insert_of_notMem,show 3 ≠ q by omega,show 3 ≠ r by omega,hqr'.ne]
    · intro hd
      have h' : 243*3 ∣ 243*(q*r^(2*h)) := by simpa only [← mul_assoc] using hd
      have hd3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 243) h'
      have hcop := hcq.mul_right (hcr.pow_right (2*h))
      exact (show ¬ 3 ∣ q*r^(2*h) from (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop) hd3
    · intro p hp
      rw [hFactors] at hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr ((le_max_left _ _).trans_lt hqL)
      · exact Or.inr ((le_max_left _ _).trans_lt hrL)
  | succ t ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨q,_,_,he⟩ := identity_extension hM hn
    exact ⟨n*q,he⟩

#print axioms lift_quadratic_linear
#print axioms anchor_lifts_two
#print axioms anchor_lifts_three
#print axioms even_power_at_minus_one
#print axioms anchor_target_exists
#print axioms quotient1786_three_prime_witness
#print axioms quotient1786_local_witness

end Ordowski224
