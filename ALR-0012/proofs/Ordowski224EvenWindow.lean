import Ordowski224EvenFirstVariation

/-! An infinite genuine family on the fixed five-prime support 31,61,151,181,421.
All positive half exponents are independent in 1 mod 15.  The rational window is
uniform in all five exponents; its intersection with the true joint local phase is empty. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Ordowski224
namespace Ordowski224.EvenFirstVariation

def mn (p:ℕ):ℚ:=((p:ℚ)^2-p+2)/2
def low (p:ℕ):ℚ:=(p:ℚ)^2/mn p
def top (p:ℕ):ℚ:=2*((p:ℚ)+1)/p

/-- Scalar bounds are for x=A(p^(2h)), not for a freely chosen local count. -/
theorem even_ratio_bounds {p h:ℕ} (hp:p.Prime) (ho:Odd p) (hh:0<h) :
    1<mn p ∧ mn p≤(residueCount (p^(2*h)):ℚ) ∧ 0<low p ∧
    low p ≤ (p^(2*h):ℕ)/(residueCount (p^(2*h)):ℚ) ∧
    (p^(2*h):ℕ)/(residueCount (p^(2*h)):ℚ) < top p := by
  let P:ℚ:=p
  let D:ℚ:=(p^(2*h):ℕ)
  let X:ℚ:=(residueCount (p^(2*h)):ℕ)
  have hP:1<P:=by dsimp [P];exact_mod_cast hp.one_lt
  have hD:P^2≤D:=by
    dsimp [D,P];exact_mod_cast Nat.pow_le_pow_right hp.pos (show 2≤2*h by omega)
  have hX:0<X:=by dsimp [X];exact_mod_cast residueCount_pos _
  have hM : 1<mn p := by
    change 1<(P^2-P+2)/2;nlinarith [mul_pos (show 0<P by linarith) (sub_pos.mpr hP)]
  have hM':0<mn p:=by linarith
  have hp2 : (0:ℚ)<2*(P+1):=by linarith
  have hm : 2*(P+1)*mn p=P*P^2+P+2 := by dsimp [P,mn];ring
  have hn:=residueCount_odd_prime_power hp ho (2*h)
  simp only [even_two_mul,↓reduceIte,pow_succ p (2*h)] at hn
  have he:=congrArg (fun n:ℕ=>(n:ℚ)) hn;push_cast at he
  have hd : 2*(P+1)*X=P*D+P+2 := by dsimp [P,D,X];push_cast;linear_combination he
  refine ⟨hM,?_,div_pos (sq_pos_of_pos (by linarith : 0<P)) hM',?_,?_⟩
  · apply (le_of_mul_le_mul_left _ hp2);rw [hm,hd];nlinarith [mul_nonneg (le_of_lt (by linarith : 0<P)) (sub_nonneg.mpr hD)]
  · change P^2/mn p≤D/X
    apply (div_le_div_iff₀ hM' hX).2
    apply le_of_mul_le_mul_left _ hp2
    have e : 2*(P+1)*(D*mn p-P^2*X)=(P+2)*(D-P^2) := by linear_combination D*hm-P^2*hd
    nlinarith [mul_nonneg (show 0≤P+2 by linarith) (sub_nonneg.mpr hD)]
  · change D/X<2*(P+1)/P
    apply (div_lt_div_iff₀ hX (by linarith)).2
    nlinarith

def fiveBase : Fin 5 → ℕ := ![31,61,151,181,421]
def fiveShift : Fin 5 → ℤ := ![2,4,10,12,28]
private theorem base_prime : ∀ i,(fiveBase i).Prime := by intro i;fin_cases i <;> norm_num [fiveBase]
private theorem base_odd : ∀ i,Odd (fiveBase i) := by decide
private theorem base_inj : Function.Injective fiveBase := by decide

def fiveRows (v:Fin 5→ℕ) (i:Fin 5) : Row 15 where
  p:=fiveBase i
  h:=v i
  neg:=false
  c:=fiveShift i
  prime:=base_prime i
  odd:=base_odd i
  signed:=by fin_cases i <;> decide

/-- The arithmetically admissible real window in integers is 1157..1160. -/
theorem five_window (v:Fin 5→ℕ) (hv:∀ i,0<v i) (K:ℤ)
    (full:(input (fiveRows v):ℤ)^2-1=K*(residueCount (input (fiveRows v)):ℤ)*predB (fiveRows v)) :
    1157≤K ∧ K≤1160 := by
  let N:ℚ:=(input (fiveRows v):ℕ)
  let A:ℚ:=(residueCount (input (fiveRows v)):ℕ)
  let D (i:Fin 5):ℚ:=(d (fiveRows v i):ℕ)
  let X (i:Fin 5):ℚ:=(residueCount (d (fiveRows v i)):ℕ)
  let M:ℚ:=∏ i,mn (fiveBase i)
  let L:ℚ:=∏ i,low (fiveBase i)
  let U:ℚ:=∏ i,top (fiveBase i)
  have hs (i:Fin 5):=even_ratio_bounds (base_prime i) (base_odd i) (hv i)
  have hX (i:Fin 5):0<X i:=by dsimp [X];exact_mod_cast residueCount_pos _
  have hD (i:Fin 5):0≤D i:=by dsimp [D];positivity
  have HA : A=∏ i,X i := by dsimp [A,X];rw [count_product (fiveRows v) base_inj,Nat.cast_prod]
  have HN : N=∏ i,D i:=by dsimp [N,input,D];rw [Nat.cast_prod]
  have hr : N/A=∏ i,D i/X i:=by rw [HN,HA,Finset.prod_div_distrib]
  have haM : M≤A := by
    rw [HA];exact Finset.prod_le_prod₀ (fun i _=>le_trans (by norm_num : (0:ℚ)≤1) (hs i).1.le) (fun i _=>(hs i).2.1)
  have hlo : L≤N/A:=by
    rw [hr];exact Finset.prod_le_prod₀ (fun i _=>(hs i).2.2.1.le) (fun i _=>(hs i).2.2.2.1)
  have hup : N/A≤U:=by
    rw [hr];exact Finset.prod_le_prod₀ (fun i _=>div_nonneg (hD i) (hX i).le) (fun i _=>(hs i).2.2.2.2.le)
  have cM : 1<M := by norm_num [M,fiveBase,mn,Fin.prod_univ_succ]
  have cL : 0<L ∧ 1156<L^2 := by norm_num [L,fiveBase,low,mn,Fin.prod_univ_succ]
  have cU : U^2*M<1161*(M-1) := by norm_num [U,M,fiveBase,top,mn,Fin.prod_univ_succ]
  have cU' : U^2<1161 := by
    by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (le_trans (by norm_num : (0:ℚ)≤1) cM.le)]
  have hA : 1<A:=lt_of_lt_of_le cM haM
  have hA0 : 0<A:=by linarith
  have hF:=congrArg (fun x:ℤ=>(x:ℚ)) full
  simp only [predB,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_one] at hF
  change N^2-1=(K:ℚ)*A*(A-1) at hF
  have h0 : L*A≤N:=(le_div_iff₀ hA0).1 hlo
  have h1 : N≤U*A:=(div_le_iff₀ hA0).1 hup
  have h0' : 1156*A^2<N^2 := by
    calc
      _ < L^2*A^2:=mul_lt_mul_of_pos_right cL.2 (sq_pos_of_pos hA0)
      _ = (L*A)^2 := (mul_pow ..).symm
      _ ≤ N^2:=pow_le_pow_left₀ (mul_nonneg cL.1.le hA0.le) h0 _
  have h1' : N^2≤U^2*A^2:=by
    rw [←mul_pow];exact pow_le_pow_left₀ (le_trans (mul_nonneg cL.1.le hA0.le) h0) h1 _
  have key : U^2*A<1161*(A-1):=by
    nlinarith [mul_nonneg (sub_nonneg.mpr cU'.le) (sub_nonneg.mpr haM)]
  have kl : (1156:ℚ)<K:=by
    by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hA0.le (sub_nonneg.mpr hA.le))]
  have ku : (K:ℚ)<1161:=by
    by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hA0.le (sub_nonneg.mpr hA.le)),
      mul_pos hA0 (sub_pos.mpr key)]
  have kl' : (1156:ℤ)<K:=by exact_mod_cast kl
  have ku' : K<(1161:ℤ):=by exact_mod_cast ku
  omega

/-- The two components of the phase condition are imposed on the same K. -/
theorem five_phase (v:Fin 5→ℕ) (hv:∀ i,(v i:ZMod 15)=1) (K:ℤ)
    (full:(input (fiveRows v):ℤ)^2-1=K*(residueCount (input (fiveRows v)):ℤ)*predB (fiveRows v)) :
    (K:ZMod 15)=8 := by
  obtain ⟨_,h₁,h₂⟩:=actual_first_variation (fiveRows v) (by decide) base_inj K full
  have hE : etas (fiveRows v)=0:=by simp [etas,eta,fiveRows]
  have c : (∑ i:Fin 5,(fiveShift i:ZMod 15))=56 := by decide
  have hS : (weights (fiveRows v):ZMod 15)=56:=by
    simp [weights,weight,fiveRows,hv,c]
  rw [hE,hS] at h₁;rw [hS] at h₂
  push_cast at h₁
  exact (show ∀ k b:ZMod 15, 2*b=2*0+56 → k*b=4*56 → k=8 by decide) _ _ h₁ h₂

theorem no_five_completion (v:Fin 5→ℕ) (hv:∀ i,0<v i) (phase:∀ i,(v i:ZMod 15)=1) :
    ¬ ∃ K:ℤ,(input (fiveRows v):ℤ)^2-1=K*(residueCount (input (fiveRows v)):ℤ)*predB (fiveRows v) := by
  rintro ⟨K,hK⟩
  obtain ⟨hl,hu⟩:=five_window v hv K hK
  have h:=five_phase v phase K hK
  interval_cases K <;> revert h <;> decide

/-- Same conclusion in the original natural-number divisibility formulation. -/
theorem five_not_dvd (v:Fin 5→ℕ) (hv:∀ i,0<v i) (phase:∀ i,v i ≡ 1 [MOD 15]) :
    let N:=∏ i,fiveBase i^(2*v i)
    ¬residueCount N*(residueCount N-1)∣N^2-1 := by
  let N:=input (fiveRows v)
  change ¬residueCount N*(residueCount N-1)∣N^2-1
  rintro ⟨K,hK⟩
  have hN:0<N:=Finset.prod_pos (fun i _=>pow_pos (base_prime i).pos _)
  have hA:=residueCount_pos N
  have eq:=congrArg (fun a:ℕ=>(a:ℤ)) hK
  rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ hN),Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub hA,Nat.cast_pow,Nat.cast_one] at eq
  apply no_five_completion v hv (fun i=>by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 (phase i))
  exact ⟨K,by change (N:ℤ)^2-1=(K:ℤ)*(residueCount N:ℤ)*((residueCount N:ℤ)-1);linear_combination eq⟩

end Ordowski224.EvenFirstVariation
#print axioms Ordowski224.EvenFirstVariation.even_ratio_bounds
#print axioms Ordowski224.EvenFirstVariation.five_window
#print axioms Ordowski224.EvenFirstVariation.five_phase
#print axioms Ordowski224.EvenFirstVariation.no_five_completion
#print axioms Ordowski224.EvenFirstVariation.five_not_dvd
