import Ordowski224PowerRatio
import Ordowski224
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.GCD.BigOperators

set_option autoImplicit false

namespace Ordowski224

/-- Every higher power contributes at least the normalized ratio at exponent two. -/
theorem powerRatio_ge_two {p e : ℕ} (hp : p.Prime) (ho : Odd p) (hp3 : 3 ≤ p)
    (he : 2 ≤ e) : PowerRatio p 2 ≤ PowerRatio p e := by
  by_cases he2 : e = 2
  · simp [he2]
  · have h := powerRatio_tail hp ho hp3 (by omega : 3 ≤ e)
    rw [powerRatio_eq_two hp ho hp3]
    apply le_trans ?_ h
    have h3 : (3:ℚ) ≤ p := by exact_mod_cast hp3
    have p0 : (0:ℚ) < p := by linarith
    have hp2 : 0 < (p:ℚ)^2-p+2 := by nlinarith [sq_nonneg ((p:ℚ)-1)]
    apply (div_le_div_iff₀ hp2 (by positivity)).mpr
    have hdiff : (0:ℚ) ≤ (p:ℚ)^2*(p^2-1) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg ((p:ℚ)-3)])
    nlinarith only [hdiff]

/-- A simple prime followed by a repeated prime has only a second-order
error when the two primes are close. Their numerical order is arbitrary. -/
theorem paired_density_bounds {u v e : ℕ} (hu : 3 ≤ u) (hv : v.Prime) (ho : Odd v)
    (hv3 : 3 ≤ v) (he : 2 ≤ e) :
    let error := |(u:ℚ)-(v:ℚ)|/((v:ℚ)*((u:ℚ)+1)) + 2/(v:ℚ)^2
    let z := (u:ℚ)/((u:ℚ)+1)*PowerRatio v e
    1-error ≤ z ∧ z ≤ 1+error := by
  dsimp only
  let U := (u:ℚ)
  let V := (v:ℚ)
  let g := (U-V)/(V*(U+1))
  let b := |U-V|/(V*(U+1))
  let c := (V+2)/V^3
  let d := 2/V^2
  let z := U/(U+1)*PowerRatio v e
  change 1-(b+d) ≤ z ∧ z ≤ 1+(b+d)
  have hU3 : 3 ≤ U := by dsimp [U]; exact_mod_cast hu
  have hV3 : 3 ≤ V := by dsimp [V]; exact_mod_cast hv3
  have hU : 0 < U := by linarith
  have hV : 0 < V := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hcb : c ≤ d := by
    dsimp [c,d]
    rw [show (2:ℚ)/V^2 = (2*V)/V^3 by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hg₁ : -b ≤ g := by
    dsimp [b,g]
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_abs_le _) (by positivity)
  have hg₂ : g ≤ b := by
    dsimp [b,g]
    exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  have heq : U/(U+1)*(1+1/V) = 1+g := by dsimp [g]; field_simp; ring
  have htwo : U/(U+1)*PowerRatio v 2 = (1+g)/(1+c) := by
    rw [powerRatio_eq_two hv ho hv3, ← heq]
    change U/(U+1)*(V^2/(V^2-V+2)) = (U/(U+1)*(1+1/V))/(1+c)
    have h1 : 0 < V^2-V+2 := by nlinarith [sq_nonneg (V-1)]
    have h2 : 0 < 1+c := by linarith
    change _ = (U/(U+1)*(1+1/V))/(1+(V+2)/V^3)
    rw [mul_div_assoc]
    congr 1
    apply (div_eq_div_iff h1.ne' h2.ne').mpr
    dsimp [c]
    field_simp
    ring
  have hlo : (1+g)/(1+c) ≤ z := by
    rw [← htwo]
    exact mul_le_mul_of_nonneg_left (powerRatio_ge_two hv ho hv3 he) (by positivity)
  have hhi : z ≤ 1+g := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (powerRatio_bounds hv ho hv3 he).2.le (by positivity)
  have hleft : 1-(b+d) ≤ (1+g)/(1+c) := by
    apply (le_div_iff₀ (by linarith : 0 < 1+c)).mpr
    nlinarith only [hcb,hg₁,mul_nonneg (show 0 ≤ b+d by positivity) hc]
  exact ⟨hleft.trans hlo, hhi.trans (by linarith)⟩

/-- A product of factors in symmetric intervals around one is bounded by the
sum of the errors. The upper bound is written after clearing its denominator. -/
theorem product_density_bounds (factors : List (ℚ × ℚ))
    (h : ∀ t ∈ factors, 0 ≤ t.2 ∧ 1-t.2 ≤ t.1 ∧ t.1 ≤ 1+t.2)
    (hs : (factors.map Prod.snd).sum ≤ 1) :
    let z := (factors.map Prod.fst).prod
    let error := (factors.map Prod.snd).sum
    1-error ≤ z ∧ (1-error)*z ≤ 1 := by
  induction factors with
  | nil => norm_num
  | cons t ts ih =>
    have ht := h t (by simp)
    have hts : ∀ f ∈ ts, 0 ≤ f.2 ∧ 1-f.2 ≤ f.1 ∧ f.1 ≤ 1+f.2 :=
      fun f hf => h f (List.mem_cons_of_mem _ hf)
    have hsum : 0 ≤ (ts.map Prod.snd).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      exact (hts f hf).1
    simp only [List.map_cons,List.sum_cons] at hs
    have hi := ih hts (by linarith)
    dsimp only at hi
    let s := (ts.map Prod.snd).sum
    let z := (ts.map Prod.fst).prod
    change t.2+s ≤ 1 at hs
    change 1-s ≤ z ∧ (1-s)*z ≤ 1 at hi
    change 1-(t.2+s) ≤ t.1*z ∧ (1-(t.2+s))*(t.1*z) ≤ 1
    have ht0 : 0 ≤ t.1 := by linarith [ht.1,ht.2.1]
    have hz0 : 0 ≤ z := by linarith [ht.1,hi.1]
    have hl : 1-(t.2+s) ≤ (1-t.2)*(1-s) := by
      nlinarith only [mul_nonneg ht.1 hsum]
    refine ⟨hl.trans (mul_le_mul ht.2.1 hi.1 (by linarith [ht.1]) ht0),?_⟩
    calc
      _ ≤ ((1-t.2)*(1-s))*(t.1*z) := mul_le_mul_of_nonneg_right hl (mul_nonneg ht0 hz0)
      _ = ((1-t.2)*t.1)*((1-s)*z) := by ring
      _ ≤ 1*1 := mul_le_mul
        (calc (1-t.2)*t.1 ≤ (1-t.2)*(1+t.2) :=
                mul_le_mul_of_nonneg_left ht.2.2 (by linarith)
              _ ≤ 1 := by nlinarith only [sq_nonneg t.2])
        hi.2 (mul_nonneg (by linarith [ht.1]) hz0) (by norm_num)
      _ = 1 := by ring


/-- If the summed errors are small enough, the only possible integral
quotient is the square of the limiting ratio. -/
theorem density_forces_square {n A scale : ℚ} {K B : ℤ} (factors : List (ℚ × ℚ))
    (h : ∀ t ∈ factors, 0 ≤ t.2 ∧ 1-t.2 ≤ t.1 ∧ t.1 ≤ 1+t.2)
    (hA : 1 < A) (hn : A < n^2) (hscale : scale^2 = (B:ℚ)) (hB : 1 ≤ B)
    (hratio : n/A = scale*(factors.map Prod.fst).prod)
    (hquot : n^2-1 = (K:ℚ)*A*(A-1))
    (hbudget : (2*(factors.map Prod.snd).sum+1/A)*((B:ℚ)+1) ≤ 1) : K = B := by
  let E := (factors.map Prod.snd).sum
  let Z := (factors.map Prod.fst).prod
  let a := 1/A
  change (2*E+a)*((B:ℚ)+1) ≤ 1 at hbudget
  have hBq : (1:ℚ) ≤ B := by exact_mod_cast hB
  have hB0 : (0:ℚ) ≤ B := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by dsimp [a]; exact (div_lt_one (by positivity)).mpr hA
  have hE : 0 ≤ E := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    exact (h f hf).1
  have hbudget1 : 2*E+a < 1 := by
    by_contra! hh
    nlinarith only [hbudget,hBq,mul_nonneg (show 0 ≤ 2*E+a-1 by linarith) hB0]
  have hDouble : ∀ t ∈ factors ++ factors, 0 ≤ t.2 ∧ 1-t.2 ≤ t.1 ∧ t.1 ≤ 1+t.2 := by
    intro t ht
    exact (List.mem_append.mp ht).elim (h t) (h t)
  have hD := product_density_bounds (factors ++ factors) hDouble (by
    simp only [List.map_append, List.sum_append]
    change E+E ≤ 1
    linarith)
  have hleft : 1-2*E ≤ Z^2 := by
    simpa [E, Z, two_mul, pow_two] using hD.1
  have hN : (n/A)^2 = (B:ℚ)*Z^2 := by
    rw [hratio,mul_pow,hscale]
  have hLow := (quotient_ratio_bounds hA hn hquot).1
  have hLB : (B:ℚ)-1 < K := by
    rw [hN] at hLow
    have h1 := mul_le_mul_of_nonneg_left hleft hB0
    have h2 : (B:ℚ)*(2*E) < 1 := by
      nlinarith only [hbudget,hE,ha,mul_nonneg (show 0 ≤ 2*E+a by positivity) hB0,
        mul_nonneg hB0 ha.le]
    nlinarith only [hLow,h1,h2]
  have hmult : (K:ℚ)*(1-a) < (B:ℚ)*Z^2 := by
    rw [← hN]
    dsimp [a]
    have hA0 : 0 < A := by linarith
    apply lt_of_mul_lt_mul_right ?_ (sq_nonneg A)
    have hcalc : (K:ℚ)*(1-1/A)*A^2 = n^2-1 := by
      rw [hquot]
      field_simp
    rw [hcalc, div_pow,div_mul_cancel₀ _ (by positivity : A^2 ≠ 0)]
    linarith
  have hden : 0 < 1-(2*E+a) := by linarith
  have hupper : (K:ℚ)*(1-(2*E+a)) < (B:ℚ) := by
    have h1 := mul_lt_mul_of_pos_left hmult hden
    have hRaw : (1-2*E)*Z^2 ≤ 1 := by
      simpa [E,Z,two_mul,pow_two] using hD.2
    have hc : 1-(2*E+a) ≤ (1-2*E)*(1-a) := by
      nlinarith only [mul_nonneg hE ha.le]
    have hb := (mul_le_mul_of_nonneg_right hc (sq_nonneg Z)).trans
      (calc
        (1-2*E)*(1-a)*Z^2 = ((1-2*E)*Z^2)*(1-a) := by ring
        _ ≤ 1*(1-a) := mul_le_mul_of_nonneg_right hRaw (by linarith)
        _ = 1-a := by ring)
    have h2 := mul_le_mul_of_nonneg_left hb hB0
    apply lt_of_mul_lt_mul_right ?_ (show 0 ≤ 1-a by linarith)
    calc
      (K:ℚ)*(1-(2*E+a))*(1-a) = (1-(2*E+a))*((K:ℚ)*(1-a)) := by ring
      _ < (1-(2*E+a))*((B:ℚ)*Z^2) := h1
      _ = (B:ℚ)*((1-(2*E+a))*Z^2) := by ring
      _ ≤ (B:ℚ)*(1-a) := h2
  have hUB : (K:ℚ) < (B:ℚ)+1 := by
    by_contra! hh
    have hdd := mul_le_mul_of_nonneg_right hh hden.le
    nlinarith only [hupper,hdd,hbudget]
  have hl : B-1 < K := by exact_mod_cast hLB
  have hu : K < B+1 := by exact_mod_cast hUB
  omega


/-- Exclude divisibility when the integer quotient would equal its limiting square. -/
theorem no_divisibility_from_density {n r : ℕ} (hr : 2 ≤ r) (hn : 4^r ≤ n)
    (hA : 1 < residueCount n) (hle : residueCount n ≤ n) (factors : List (ℚ × ℚ))
    (h : ∀ t ∈ factors, 0 ≤ t.2 ∧ 1-t.2 ≤ t.1 ∧ t.1 ≤ 1+t.2)
    (hratio : (n:ℚ)/residueCount n = 2^r*(factors.map Prod.fst).prod)
    (hbudget : (2*(factors.map Prod.snd).sum+1/(residueCount n:ℚ))*((4:ℚ)^r+1) ≤ 1) :
    ¬ (residueCount n*(residueCount n-1) ∣ n^2-1) := by
  rintro ⟨k,heq⟩
  have h4 : 4 ≤ (4:ℕ)^r := Nat.le_pow (by omega)
  have hn1 : 1 < n := by omega
  have hn0 : 0 < n := by omega
  have hns : 1 ≤ n^2 := by nlinarith
  have hAs : 1 ≤ residueCount n := hA.le
  have hnq : (1:ℚ) < n := by exact_mod_cast hn1
  have hAq : (1:ℚ) < residueCount n := by exact_mod_cast hA
  have hleq : (residueCount n:ℚ) ≤ n := by exact_mod_cast hle
  have hN : (residueCount n:ℚ) < (n:ℚ)^2 := by
    nlinarith only [hleq,mul_pos (sub_pos.mpr hnq) (show (0:ℚ)<n by linarith)]
  have hcast := congrArg (fun x : ℕ => (x:ℚ)) heq
  push_cast [Nat.cast_sub hns, Nat.cast_sub hAs] at hcast
  have hQ : (n:ℚ)^2-1 = (k:ℤ)*(residueCount n:ℚ)*((residueCount n:ℚ)-1) := by
    push_cast
    linear_combination hcast
  have hpow : ((2:ℚ)^r)^2 = (((4:ℤ)^r:ℤ):ℚ) := by
    push_cast
    rw [← pow_mul, Nat.mul_comm r, pow_mul]
    norm_num
  have hB : (1:ℤ) ≤ 4^r := by
    simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) (by decide : (1:ℤ) ≤ 4) r
  have he := density_forces_square factors h hAq hN hpow hB hratio hQ (by push_cast; exact hbudget)
  have heI := congrArg (fun x : ℕ => (x:ℤ)) heq
  push_cast [Nat.cast_sub hns, Nat.cast_sub hAs] at heI
  rw [he] at heI
  have hpowI : ((2:ℤ)^r)^2 = (4:ℤ)^r := by
    rw [← pow_mul, Nat.mul_comm r, pow_mul]
    norm_num
  have ht : (2:ℤ) < 2^r := by
    have ht' : (4:ℕ) ≤ 2^r := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hr
    exact_mod_cast (show 2 < (2:ℕ)^r by omega)
  have htbound := square_quotient_bound (by exact_mod_cast hn0)
    (by exact_mod_cast residueCount_pos n) ht
    (show (n:ℤ)^2-1 = ((2:ℤ)^r)^2*(residueCount n:ℤ)*((residueCount n:ℤ)-1) by
      rw [hpowI]
      linear_combination heI)
  have hnI : (4:ℤ)^r ≤ n := by exact_mod_cast hn
  rw [hpowI] at htbound
  linarith


/-- One prime power, or a pair consisting of one first power and one higher power. -/
inductive DensityBlock
  | single (p e : ℕ)
  | paired (u v e : ℕ)

def DensityBlock.valid : DensityBlock → Prop
  | .single p e => p.Prime ∧ 5 ≤ p ∧ 0 < e
  | .paired u v e => u.Prime ∧ v.Prime ∧ 5 ≤ u ∧ 5 ≤ v ∧ u ≠ v ∧ 2 ≤ e

def DensityBlock.modulus : DensityBlock → ℕ
  | .single p e => p^e
  | .paired u v e => u*v^e

def DensityBlock.weight : DensityBlock → ℕ
  | .single _ _ => 1
  | .paired _ _ _ => 2

def DensityBlock.error : DensityBlock → ℚ
  | .single p _ => 1/(p:ℚ)
  | .paired u v _ => |(u:ℚ)-(v:ℚ)|/((v:ℚ)*((u:ℚ)+1))+2/(v:ℚ)^2

def DensityBlock.ratio (b : DensityBlock) : ℚ :=
  (b.modulus:ℚ)/(2^b.weight * (residueCount b.modulus:ℚ))

private theorem two_count_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (2:ℚ)*(residueCount p:ℚ) = (p:ℚ)+1 := by
  exact_mod_cast (show 2*residueCount p = p+1 by
    rw [residueCount_odd_prime hp ho]
    obtain ⟨k,hk⟩ := ho
    omega)

private theorem densityBlock_interval (b : DensityBlock) (hb : b.valid) :
    0 ≤ b.error ∧ 1-b.error ≤ b.ratio ∧ b.ratio ≤ 1+b.error := by
  cases b with
  | single p e =>
    obtain ⟨hp,hp5,he⟩ := hb
    have hp3 : 3 ≤ p := by omega
    have hpo := hp.odd_of_ne_two (by omega)
    have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
    have heq : (DensityBlock.single p e).ratio = PowerRatio p e := by
      simp [DensityBlock.ratio, DensityBlock.modulus, DensityBlock.weight, PowerRatio]
    rw [heq]
    change 0 ≤ 1/(p:ℚ) ∧ 1-1/(p:ℚ) ≤ PowerRatio p e ∧ PowerRatio p e ≤ 1+1/(p:ℚ)
    refine ⟨by positivity, ?_⟩
    by_cases h1 : e = 1
    · subst e
      unfold PowerRatio
      simp only [pow_one]
      rw [two_count_prime hp hpo]
      constructor
      · have hh := one_div_le_one_div_of_le hp0 (show (p:ℚ) ≤ (p:ℚ)+1 by linarith)
        have hid : (p:ℚ)/((p:ℚ)+1) = 1-1/((p:ℚ)+1) := by field_simp; ring
        rw [hid]
        linarith
      · have hh : (p:ℚ)/((p:ℚ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        exact hh.trans (le_add_of_nonneg_right (by positivity))
    · have hh := powerRatio_bounds hp hpo hp3 (by omega : 2 ≤ e)
      exact ⟨(sub_le_self _ (by positivity)).trans hh.1.le,hh.2.le⟩
  | paired u v e =>
    obtain ⟨hu,hv,hu5,hv5,huv,he⟩ := hb
    have huo := hu.odd_of_ne_two (by omega)
    have hvo := hv.odd_of_ne_two (by omega)
    have hu0 : (0:ℚ) < u := by exact_mod_cast hu.pos
    have hv0 : (0:ℚ) < v := by exact_mod_cast hv.pos
    let _ : NeZero u := ⟨hu.ne_zero⟩
    let _ : NeZero (v^e) := ⟨pow_ne_zero _ hv.ne_zero⟩
    have hcop := ((Nat.coprime_primes hu hv).mpr huv).pow_right e
    have hratio : (DensityBlock.paired u v e).ratio = (u:ℚ)/((u:ℚ)+1)*PowerRatio v e := by
      unfold DensityBlock.ratio DensityBlock.modulus DensityBlock.weight PowerRatio
      rw [residueCount_mul hcop]
      push_cast
      rw [show (residueCount u:ℚ) = ((u:ℚ)+1)/2 by linarith [two_count_prime hu huo]]
      have hvp : (0:ℚ) < residueCount (v^e) := by exact_mod_cast residueCount_pos (v^e)
      field_simp
    rw [hratio]
    exact ⟨by unfold DensityBlock.error; positivity,
      paired_density_bounds (by omega) hv hvo (by omega) he⟩

private theorem densityBlock_size (b : DensityBlock) (hb : b.valid) :
    4^b.weight ≤ b.modulus := by
  cases b with
  | single p e =>
    obtain ⟨hp,hp5,he⟩ := hb
    exact (show 4 ≤ p by omega).trans (Nat.le_pow he)
  | paired u v e =>
    obtain ⟨hu,hv,hu5,hv5,_,he⟩ := hb
    have hvp : 25 ≤ v^e := (pow_le_pow_left₀ (by decide : (0:ℕ) ≤ 5) hv5 2).trans
      (pow_le_pow_right₀ (by omega : 1 ≤ v) he)
    exact (show 16 ≤ 5*25 by decide).trans (Nat.mul_le_mul hu5 hvp)

private theorem densityBlock_count (b : DensityBlock) (hb : b.valid) :
    2 ≤ residueCount b.modulus := by
  have hpos : 0 < b.modulus := (pow_pos (by decide : (0:ℕ)<4) _).trans_le (densityBlock_size b hb)
  have hgt : 1 < b.modulus := (show 1 < 4^b.weight by
    cases b <;> norm_num [DensityBlock.weight]).trans_le (densityBlock_size b hb)
  rw [residueCount, ite_eq_right hpos.ne']
  have hz : 0 ∈ (Finset.range b.modulus).image (fun x => x^2 % b.modulus) := by
    exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hpos,by simp⟩
  have ho : 1 ∈ (Finset.range b.modulus).image (fun x => x^2 % b.modulus) := by
    exact Finset.mem_image.mpr ⟨1,Finset.mem_range.mpr hgt,by simp [Nat.mod_eq_of_lt hgt]⟩
  have hsub : ({0,1}:Finset ℕ) ⊆ (Finset.range b.modulus).image (fun x => x^2 % b.modulus) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  exact (show ({0,1}:Finset ℕ).card = 2 by decide) ▸ Finset.card_le_card hsub

private theorem grouped_density (blocks : List DensityBlock)
    (hvalid : ∀ b ∈ blocks, b.valid)
    (hcop : blocks.Pairwise (fun a b => a.modulus.Coprime b.modulus)) :
    let n := (blocks.map DensityBlock.modulus).prod
    let r := (blocks.map DensityBlock.weight).sum
    let Z := (blocks.map DensityBlock.ratio).prod
    4^r ≤ n ∧ (n:ℚ)/residueCount n = 2^r*Z ∧
      residueCount n = (blocks.map (fun b => residueCount b.modulus)).prod := by
  induction blocks with
  | nil =>
    change 4^0 ≤ (1:ℕ) ∧ (1:ℚ)/residueCount 1 = 2^0*1 ∧ residueCount 1 = 1
    have h : residueCount 1 = 1 := by decide +kernel
    norm_num [h]
  | cons b bs ih =>
    obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp hcop
    have hb := hvalid b (by simp)
    have ⟨hn, hr, hcount⟩ := ih (fun f hf => hvalid f (List.mem_cons_of_mem _ hf)) htail
    let n := (bs.map DensityBlock.modulus).prod
    let r := (bs.map DensityBlock.weight).sum
    let Z := (bs.map DensityBlock.ratio).prod
    change 4^r ≤ n at hn
    change (n:ℚ)/residueCount n = 2^r*Z at hr
    change residueCount n = _ at hcount
    change 4^(b.weight+r) ≤ b.modulus*n ∧
      ((b.modulus*n:ℕ):ℚ)/residueCount (b.modulus*n) = 2^(b.weight+r)*(b.ratio*Z) ∧
      residueCount (b.modulus*n) = residueCount b.modulus*(bs.map (fun b => residueCount b.modulus)).prod
    have hbn : 0 < b.modulus := (pow_pos (by decide : (0:ℕ)<4) _).trans_le (densityBlock_size b hb)
    have hn0 : 0 < n := (pow_pos (by decide : (0:ℕ)<4) _).trans_le hn
    let _ : NeZero b.modulus := ⟨hbn.ne'⟩
    let _ : NeZero n := ⟨hn0.ne'⟩
    have hcop' : b.modulus.Coprime n := Nat.coprime_list_prod_right_iff.mpr (by
      intro a ha
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
      exact hfirst f hf)
    rw [residueCount_mul hcop']
    refine ⟨by rw [pow_add]; exact Nat.mul_le_mul (densityBlock_size b hb) hn, ?_,
      congrArg (fun a => residueCount b.modulus*a) hcount⟩
    push_cast
    rw [← div_mul_div_comm, hr, pow_add]
    unfold DensityBlock.ratio
    have hA : (0:ℚ) < residueCount b.modulus := by exact_mod_cast residueCount_pos b.modulus
    field_simp

/-- An end-to-end exclusion for any admissible pairing satisfying the error budget. -/
theorem paired_density_exclusion (blocks : List DensityBlock)
    (hvalid : ∀ b ∈ blocks, b.valid)
    (hcop : blocks.Pairwise (fun a b => a.modulus.Coprime b.modulus))
    {n r : ℕ} (hn : n = (blocks.map DensityBlock.modulus).prod)
    (hr : r = (blocks.map DensityBlock.weight).sum) (hr2 : 2 ≤ r)
    (hbudget : (2*(blocks.map DensityBlock.error).sum+1/(residueCount n:ℚ))*((4:ℚ)^r+1) ≤ 1) :
    ¬ (residueCount n*(residueCount n-1) ∣ n^2-1) := by
  obtain ⟨hsize,hratio,hcount⟩ := grouped_density blocks hvalid hcop
  rw [← hn] at hsize hratio hcount
  rw [← hr] at hsize hratio
  have hn0 : 0 < n := (pow_pos (by decide : (0:ℕ)<4) _).trans_le hsize
  have hle : residueCount n ≤ n := by
    rw [residueCount, ite_eq_right hn0.ne']
    exact Finset.card_image_le.trans (by simp)
  have hA : 1 < residueCount n := by
    cases blocks with
    | nil => simp at hr; omega
    | cons b bs =>
      have h2 := densityBlock_count b (hvalid b (by simp))
      have htail : 0 < (bs.map fun b => residueCount b.modulus).prod := by
        apply List.prod_pos
        intro a ha
        obtain ⟨f,_,rfl⟩ := List.mem_map.mp ha
        exact residueCount_pos f.modulus
      rw [hcount,List.map_cons,List.prod_cons]
      exact (show 1 < 2*1 by decide).trans_le (Nat.mul_le_mul h2 htail)
  refine no_divisibility_from_density hr2 hsize hA hle
    (blocks.map (fun b => (b.ratio,b.error))) ?_ ?_ ?_
  · intro t ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    exact densityBlock_interval b (hvalid b hb)
  · simpa [List.map_map, Function.comp_def] using hratio
  · simpa [List.map_map, Function.comp_def] using hbudget

#print axioms powerRatio_ge_two
#print axioms paired_density_bounds
#print axioms product_density_bounds
#print axioms density_forces_square
#print axioms no_divisibility_from_density
#print axioms paired_density_exclusion

end Ordowski224
