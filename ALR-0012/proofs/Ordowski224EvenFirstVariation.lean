import Ordowski224PrimePower
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic

/-! Actual count and input derivatives for synchronized even-exponent rows.
All counts include zero. No index, rank, or prime-order bound is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Ordowski224
namespace Ordowski224.EvenFirstVariation

private theorem square_zero_pow {R : Type*} [CommRing R] (z : R)
    (hz : z^2=0) (m : ℕ) : (1+z)^m=1+(m:R)*z := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (k:R)*hz

private theorem count_step {R : Type*} [CommRing R] {p:ℕ} (hp:p.Prime)
    (ho:Odd p) (k:ℕ) :
    2*(residueCount (p^(2*(k+1))):R) =
    2*(residueCount (p^(2*k)):R)+(p:R)^(2*k+1)*(p-1) := by
  obtain ⟨j,hj⟩ := ho
  have hne : p≠2 := by omega
  have hd : 2∣p^(2*k+1)*(p-1) := dvd_mul_of_dvd_right (show 2∣p-1 by omega) _
  have hr:=residueCount_prime_power_step (e:=2*k) hp hne
  have e : 2*residueCount (p^(2*(k+1))) =
      2*residueCount (p^(2*k)) + p^(2*k+1)*(p-1) := by
    rw [show 2*(k+1)=2*k+2 by omega,hr,Nat.mul_add,Nat.mul_div_cancel' hd]
  have h:=congrArg (fun a:ℕ=>(a:R)) e
  simpa [Nat.cast_sub hp.one_lt.le] using h

private theorem signed_plus {R:Type*} [CommRing R] {p:ℕ} (hp:p.Prime)
    (ho:Odd p) (z:R) (hz:z^2=0) (hs:(p:R)=1+z) (k:ℕ) :
    2*((residueCount (p^(2*k)):R)-1)=(k:R)*z ∧ (p:R)^(4*k)=1+4*(k:R)*z := by
  constructor
  · induction k with
    | zero =>
      have h : residueCount 1=1 := by decide
      simp [h]
    | succ k ih =>
      have hi := count_step (R:=R) hp ho k
      rw [hs,square_zero_pow z hz] at hi
      push_cast at hi ⊢
      linear_combination hi + ih + (2*(k:R)+1)*hz
  · rw [hs,square_zero_pow z hz]
    push_cast; ring

private theorem signed_minus {R:Type*} [CommRing R] {p:ℕ} (hp:p.Prime)
    (ho:Odd p) (z:R) (hz:z^2=0) (hs:(p:R)= -1+z) (k:ℕ) :
    2*((residueCount (p^(2*k)):R)-1)=2*(k:R)-(k:R)*(2*k+1)*z ∧
    (p:R)^(4*k)=1-4*(k:R)*z := by
  have hp2 : (p:R)^2=1+(-2*z) := by
    rw [hs];linear_combination hz
  have hm : (-2*z)^2=0 := by linear_combination 4*hz
  have oddpow (a:ℕ) : (p:R)^(2*a+1)= -1+(2*(a:R)+1)*z := by
    rw [pow_succ, pow_mul,hp2,square_zero_pow _ hm,hs]
    linear_combination -2*(a:R)*hz
  constructor
  · induction k with
    | zero =>
      have h : residueCount 1=1 := by decide
      simp [h]
    | succ k ih =>
      have hi := count_step (R:=R) hp ho k
      rw [oddpow k,hs] at hi
      push_cast
      linear_combination hi + ih + (2*(k:R)+1)*hz
  · rw [show 4*k=2*(2*k) by omega,pow_mul,hp2,square_zero_pow _ hm]
    push_cast;ring

/-- Negative rows have half exponent exactly Q*h; positive rows have half exponent h.
c is the signed lift (p-epsilon)/Q. The defining condition is an integer equality. -/
structure Row (Q:ℕ) where
  p : ℕ
  h : ℕ
  neg : Bool
  c : ℤ
  prime : p.Prime
  odd : Odd p
  signed : (p:ℤ)=(if neg then -1 else 1)+(Q:ℤ)*c

def halfExp {Q:ℕ} (r:Row Q) := if r.neg then Q*r.h else r.h
def d {Q:ℕ} (r:Row Q) := r.p^(2*halfExp r)
def eta {Q:ℕ} (r:Row Q) : ℤ := if r.neg then r.h else 0
def weight {Q:ℕ} (r:Row Q) : ℤ := if r.neg then 0 else (r.h:ℤ)*r.c

private theorem qnil (Q:ℕ) : (Q:ZMod (Q^2))^2=0 := by
  rw [←Nat.cast_pow]; exact ZMod.natCast_self (Q^2)

/-- First-order variations on the genuine p^(2k) input and its zero-inclusive count. -/
theorem row_variations {Q:ℕ} (r:Row Q) :
    2*((residueCount (d r):ZMod (Q^2))-1)=(Q:ZMod (Q^2))*((2*eta r+weight r:ℤ):ZMod (Q^2)) ∧
    ((d r:ℕ):ZMod (Q^2))^2=1+(Q:ZMod (Q^2))*(4*(weight r:ZMod (Q^2))) := by
  let R:=ZMod (Q^2)
  let z : R := (Q:R)*(r.c:R)
  have hz : z^2=0 := by dsimp [z];rw [mul_pow,qnil,zero_mul]
  have hs:=congrArg (fun a:ℤ=>(a:R)) r.signed
  cases en:r.neg with
  | false =>
    simp [en] at hs
    obtain ⟨h1,h2⟩:=signed_plus r.prime r.odd z hz hs r.h
    simp only [d,halfExp,eta,weight,en,ite_false,Bool.false_eq_true,Nat.cast_pow,←pow_mul]
    dsimp [z] at h1 h2
    push_cast
    constructor
    · convert h1 using 1; ring
    · rw [show 2*r.h*2=4*r.h by omega,h2];ring
  | true =>
    simp [en] at hs
    obtain ⟨h1,h2⟩:=signed_minus r.prime r.odd z hz hs (Q*r.h)
    simp only [d,halfExp,eta,weight,en,ite_true,Nat.cast_pow,←pow_mul]
    dsimp [z] at h1 h2
    push_cast at h1 h2 ⊢
    constructor
    · linear_combination h1 - (r.h:R)*(2*(Q:R)*(r.h:R)+1)*(r.c:R)*qnil Q
    · rw [show 2*(Q*r.h)*2=4*(Q*r.h) by omega,h2]
      linear_combination -4*(r.h:R)*(r.c:R)*qnil Q


private theorem prod_linear {R:Type*} [CommRing R] {ι:Type*} (s:Finset ι) (q:R)
    (hq:q^2=0) (w:ι→R) : ∏ i ∈ s,(1+q*w i)=1+q*∑ i ∈ s,w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,ih]
    linear_combination w a*(∑ i ∈ s,w i)*hq

variable {ι:Type*} [Fintype ι] {Q:ℕ}

/-- The actual input product; the distinct prime support is asserted at the theorem. -/
def input (rows:ι→Row Q) := ∏ i, d (rows i)
def etas (rows:ι→Row Q) : ℤ := ∑ i,eta (rows i)
def weights (rows:ι→Row Q) : ℤ := ∑ i,weight (rows i)
def predB (rows:ι→Row Q) : ℤ := (residueCount (input rows):ℤ)-1

private theorem local_count_prod {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ s, d i ≠ 0)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j)) :
    residueCount (∏ i ∈ s, d i) = ∏ i ∈ s, residueCount (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [residueCount]
  | @insert a s ha ih =>
    have hd' : ∀ i ∈ s, d i ≠ 0 := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have hc' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j) :=
      fun i hi j hj hne => hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    let _ : NeZero (d a) := ⟨hd a (Finset.mem_insert_self _ _)⟩
    let _ : NeZero (∏ i ∈ s, d i) := ⟨Finset.prod_ne_zero_iff.mpr hd'⟩
    have hca : Nat.Coprime (d a) (∏ i ∈ s, d i) := Nat.coprime_prod_right_iff.mpr
      fun j hj => hc a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, residueCount_mul hca, ih hd' hc']


theorem count_product (rows:ι→Row Q) (hinj:Function.Injective (fun i=>(rows i).p)) :
    residueCount (input rows)=∏ i,residueCount (d (rows i)) := by
  apply local_count_prod
  · intro i _; exact pow_ne_zero _ (rows i).prime.ne_zero
  · intro i _ j _ hij
    exact (((rows i).prime.coprime_iff_not_dvd.mpr
      (fun hh => hij (hinj ((Nat.prime_dvd_prime_iff_eq (rows i).prime (rows j).prime).1 hh)))).pow_left _).pow_right _

private theorem cancel_layer (Q:ℕ) (hQ:0<Q) (a b:ℤ)
    (h:(Q:ZMod (Q^2))*(a:ZMod (Q^2))=(Q:ZMod (Q^2))*(b:ZMod (Q^2))) :
    (a:ZMod Q)=(b:ZMod Q) := by
  apply (ZMod.intCast_eq_intCast_iff a b Q).2
  have hx: ((Q:ℤ)*a:ℤ) ≡ ((Q:ℤ)*b:ℤ) [ZMOD ((Q^2:ℕ):ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).1; push_cast; exact h
  apply Int.ModEq.mul_left_cancel' (show (Q:ℤ)≠0 by exact_mod_cast hQ.ne')
  simpa [pow_two] using hx

/-- True product expansions on Q²; no full equation is used here. -/
theorem product_variations (rows:ι→Row Q) (hOdd:Odd Q)
    (hinj:Function.Injective (fun i=>(rows i).p)) :
    ((Q:ℤ)∣predB rows) ∧
    2*(predB rows:ZMod (Q^2))=(Q:ZMod (Q^2))*((2*etas rows+weights rows:ℤ):ZMod (Q^2)) ∧
    (input rows:ZMod (Q^2))^2=1+(Q:ZMod (Q^2))*(4*(weights rows:ZMod (Q^2))) := by
  let R:=ZMod (Q^2)
  obtain ⟨t,ht⟩:=hOdd.pow (n:=2)
  let half:R:=(t+1:ℕ)
  have H:2*half=1 := by
    have h : ((Q^2:ℕ):R)=0:=ZMod.natCast_self _
    have ht' := congrArg (fun m:ℕ=>(m:R)) ht
    change ((Q^2:ℕ):R)=((2*t+1:ℕ):R) at ht'
    rw [h] at ht';push_cast at ht';dsimp [half];push_cast;linear_combination -ht'
  let deriv (i:ι):ℤ:=2*eta (rows i)+weight (rows i)
  have hi (i:ι) : (residueCount (d (rows i)):R)=1+(Q:R)*(half*(deriv i:R)) := by
    have h: 2*((residueCount (d (rows i)):R)-1)=(Q:R)*(deriv i:R):=(row_variations (rows i)).1
    linear_combination half*h-((residueCount (d (rows i)):R)-1)*H
  have sumD : (∑ i,deriv i)=2*etas rows+weights rows := by
    simp [deriv,etas,weights,Finset.sum_add_distrib,Finset.mul_sum]
  have prodD : (predB rows:R)=(Q:R)*(half*((2*etas rows+weights rows:ℤ):R)) := by
    dsimp [predB]
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_one,count_product rows hinj,Nat.cast_prod]
    simp_rw [hi];rw [prod_linear _ _ (qnil Q),←Finset.mul_sum,←Int.cast_sum,sumD];ring
  constructor
  · have hQ:0<Q:=by obtain ⟨j,hj⟩:=hOdd;omega
    have : NeZero (Q^2):=⟨pow_ne_zero _ hQ.ne'⟩
    let w:=half*((2*etas rows+weights rows:ℤ):R)
    have e : (predB rows:R)=(((Q:ℤ)*(w.val:ℤ):ℤ):R) := by
      push_cast;rw [ZMod.natCast_zmod_val];exact prodD
    have hd: ((Q^2:ℕ):ℤ) ∣ (Q:ℤ)*w.val-predB rows :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
    have hq : (Q:ℤ)∣((Q^2:ℕ):ℤ) := by simp [pow_two]
    exact (dvd_iff_dvd_of_dvd_sub (hq.trans hd)).1 (dvd_mul_right (Q:ℤ) (w.val:ℤ))
  constructor
  · rw [prodD];linear_combination (Q:R)*((2*etas rows+weights rows:ℤ):R)*H
  · rw [input,Nat.cast_prod,←Finset.prod_pow]
    simp_rw [(row_variations _).2]
    rw [prod_linear _ _ (qnil Q),←Finset.mul_sum,←Int.cast_sum];rfl

/-- Both first-order restrictions derive from one complete equality for the genuine input. -/
theorem actual_first_variation (rows:ι→Row Q) (hOdd:Odd Q)
    (hinj:Function.Injective (fun i=>(rows i).p)) (K:ℤ)
    (full:(input rows:ℤ)^2-1=K*(residueCount (input rows):ℤ)*predB rows) :
    ((Q:ℤ)∣predB rows) ∧
    let b:=predB rows/(Q:ℤ)
    (2*(b:ZMod Q)=2*(etas rows:ZMod Q)+(weights rows:ZMod Q)) ∧
    ((K:ZMod Q)*(b:ZMod Q)=4*(weights rows:ZMod Q)) := by
  let R:=ZMod (Q^2)
  obtain ⟨hd,h1,h2⟩:=product_variations rows hOdd hinj
  have hQ:0<Q:=by obtain ⟨t,ht⟩:=hOdd;omega
  let b:=predB rows/(Q:ℤ)
  have hB : (Q:ℤ)*b=predB rows := Int.mul_ediv_cancel' hd
  have hB' := congrArg (fun z:ℤ=>(z:R)) hB
  push_cast at hB'
  refine ⟨hd,?_,?_⟩
  · have h:=cancel_layer Q hQ (2*b) (2*etas rows+weights rows) (by
      push_cast;rw [←hB'] at h1;push_cast at h1;linear_combination h1)
    push_cast at h;exact h
  · have hF := congrArg (fun a:ℤ=>(a:R)) full
    have hA : (residueCount (input rows):ℤ)=1+predB rows := by simp [predB]
    rw [hA] at hF;push_cast at hF
    rw [←hB'] at hF
    have h:=cancel_layer Q hQ (K*b) (4*weights rows) (by
      push_cast
      linear_combination h2-hF-(K:R)*(b:R)^2*qnil Q)
    push_cast at h;exact h

end Ordowski224.EvenFirstVariation
#print axioms Ordowski224.EvenFirstVariation.row_variations
#print axioms Ordowski224.EvenFirstVariation.product_variations
#print axioms Ordowski224.EvenFirstVariation.actual_first_variation
