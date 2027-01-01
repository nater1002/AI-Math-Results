import Ordowski224PrimePower
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! True simple prime rows translated together. All the signs refer to the same input;
multiplicities, including those at 2, are retained in the certificates. -/
set_option autoImplicit false
noncomputable section
open Polynomial
open scoped BigOperators Polynomial
namespace Ordowski224.Translated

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

variable {ι:Type*} [Fintype ι]

def U {R:Type*} [CommRing R] (c:ι→R) : R[X] := ∏ i,(X+C (c i))
def V {R:Type*} [CommRing R] (c:ι→R) : R[X] := ∏ i,(2*(X+C (c i))-1)
def F {R:Type*} [CommRing R] (c:ι→R) (count h:R) := C count*U c-C h
def G {R:Type*} [CommRing R] (c:ι→R) (core s:R) := C core*V c-C s

theorem F_degree {R:Type*} [CommRing R] [IsDomain R] [Nonempty ι] (c:ι→R)
    (count h:R) (hC:count≠0) : (F c count h).natDegree=Fintype.card ι := by
  have d:(U c).natDegree=Fintype.card ι:=by
    rw [U,natDegree_prod_of_monic _ _ (fun i _=>monic_X_add_C _)]
    simp
  have d' : (C count*U c).natDegree=Fintype.card ι := (natDegree_C_mul hC).trans d
  have hc : (C h).natDegree<(C count*U c).natDegree:=by
    rw [natDegree_C,d'];exact Fintype.card_pos
  exact (natDegree_sub_eq_left_of_natDegree_lt hc).trans d'

theorem F_eval {R:Type*} [CommRing R] (c:ι→R) (count h t:R) :
    (F c count h).eval t=count*(∏ i,(t+c i))-h := by
  simp [F,U,eval_prod]

theorem G_eval {R:Type*} [CommRing R] (c:ι→R) (core s t:R) :
    (G c core s).eval t=core*(∏ i,(2*(t+c i)-1))-s := by
  simp [G,V,eval_prod]

def n (M:ℕ) (p:ι→ℕ) := M*∏ i,p i

structure SimpleInput (M:ℕ) (p:ι→ℕ) (t:ℤ) (c:ι→ℤ) : Prop where
  core : 0<M
  primes : ∀ i,(p i).Prime
  odd : ∀ i,Odd (p i)
  distinct : Function.Injective p
  primeToCore : ∀ i,M.Coprime (p i)
  translate : ∀ i,(p i:ℤ)=2*(t+c i)-1

/-- Exact values of both polynomials at the *same* translate. The core retains its zero-inclusive count. -/
theorem actual_values {M:ℕ} {p:ι→ℕ} {t:ℤ} {c:ι→ℤ} (v:SimpleInput M p t c) (h s:ℤ) :
    (F c (residueCount M:ℤ) h).eval t=(residueCount (n M p):ℤ)-h ∧
    (G c (M:ℤ) s).eval t=(n M p:ℤ)-s := by
  have hp (i:ι): 0<p i := (v.primes i).pos
  have hc : M.Coprime (∏ i,p i) := Nat.coprime_prod_right_iff.mpr (fun i _ => v.primeToCore i)
  have : NeZero M :=⟨v.core.ne'⟩
  have : NeZero (∏ i,p i):=⟨(Finset.prod_pos (fun i _=>hp i)).ne'⟩
  have cp:residueCount (∏ i,p i)=∏ i,residueCount (p i):=by
    apply local_count_prod _ p (fun i _=>(hp i).ne')
    intro i _ j _ hij
    exact (v.primes i).coprime_iff_not_dvd.mpr (fun hd=>hij (v.distinct
      ((Nat.prime_dvd_prime_iff_eq (v.primes i) (v.primes j)).1 hd)))
  have x (i:ι): (residueCount (p i):ℤ)=t+c i := by
    rw [residueCount_odd_prime (v.primes i) (v.odd i)]
    have ht:=v.translate i
    obtain ⟨a,ha⟩:=v.odd i
    omega
  rw [F_eval,G_eval,n,residueCount_mul hc,cp,Nat.cast_mul,Nat.cast_prod,Nat.cast_mul,Nat.cast_prod]
  simp [x,v.translate]

/-- Evaluation of the integral Bézout identity. No monic/generic specialization or
independence between the two signs is assumed. -/
theorem gcd_eval_dvd (f g:ℤ[X]) (H:f.natDegree≠0 ∨ g.natDegree≠0) (t:ℤ) :
    Int.gcd (f.eval t) (g.eval t)∣(f.resultant g).natAbs := by
  obtain ⟨a,b,_,_,he⟩:=exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl H
  have h:=congrArg (fun u:ℤ[X]=>u.eval t) he
  simp only [eval_add,eval_mul,eval_C] at h
  apply Int.natCast_dvd_natCast.1;apply Int.dvd_natAbs.2
  rw [←h]
  exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

/-- Applies to h=0 (A) and 1 (A-1), and in fact to any integer offset. -/
theorem actual_gcd_resultant [Nonempty ι] {M:ℕ} {p:ι→ℕ} {t:ℤ} {c:ι→ℤ}
    (v:SimpleInput M p t c) (h s:ℤ) :
    Int.gcd ((residueCount (n M p):ℤ)-h) ((n M p:ℤ)-s) ∣
    ((F c (residueCount M:ℤ) h).resultant (G c (M:ℤ) s)).natAbs := by
  obtain ⟨hf,hg⟩:=actual_values v h s
  rw [←hf,←hg]
  apply gcd_eval_dvd
  left;rw [F_degree _ _ _ (by exact_mod_cast (residueCount_pos M).ne')]
  exact Fintype.card_ne_zero

private theorem allocated {m u v:ℕ} (hm:0<m) (h:m∣u*v) :
    m/Nat.gcd m u ∣ Nat.gcd m v := by
  let g:=Nat.gcd m u
  have hg:0<g:=Nat.gcd_pos_of_pos_left _ hm
  have hg' : g∣m:=Nat.gcd_dvd_left _ _
  have hd : m∣g*v:=dvd_gcd_mul_iff_dvd_mul.mpr h
  have eq:g*(m/g)=m:=Nat.mul_div_cancel' hg'
  have hv:m/g∣v:=Nat.dvd_of_mul_dvd_mul_left hg (by simpa [eq] using hd)
  exact Nat.dvd_gcd (Nat.div_dvd_of_dvd hg') hv

/-- The canonical complete signed allocation (B at h=1, A at h=0). This counts
the dyadic overlap exactly once in the product and never assumes the signs coprime. -/
theorem complete_signed_resultants [Nonempty ι] {M:ℕ} {p:ι→ℕ} {t:ℤ} {c:ι→ℤ}
    (v:SimpleInput M p t c) (h:ℤ) (hm:0<((residueCount (n M p):ℤ)-h).natAbs)
    (paid:((residueCount (n M p):ℤ)-h).natAbs∣(n M p)^2-1) :
    let m:=((residueCount (n M p):ℤ)-h).natAbs
    let a:=Nat.gcd m (n M p-1)
    let b:=m/a
    let R:ℤ→ℕ:=fun s=>((F c (residueCount M:ℤ) h).resultant (G c (M:ℤ) s)).natAbs
    a∣R 1 ∧ b∣R (-1) ∧ m∣R 1*R (-1) := by
  let m:=((residueCount (n M p):ℤ)-h).natAbs
  let N:=n M p
  let g:=Nat.gcd m (N-1)
  let R:ℤ→ℕ:=fun s=>((F c (residueCount M:ℤ) h).resultant (G c (M:ℤ) s)).natAbs
  have hn:0<N:=Nat.mul_pos v.core (Finset.prod_pos (fun i _=>(v.primes i).pos))
  have hminus:((N:ℤ)-1).natAbs=N-1:=by
    have h:((N:ℤ)-1)=((N-1:ℕ):ℤ):=by rw [Nat.cast_sub hn,Nat.cast_one]
    simp [h]
  have hplus:((N:ℤ)-(-1)).natAbs=N+1:=by rw [sub_neg_eq_add,←Nat.cast_add_one,Int.natAbs_natCast]
  have r1:=actual_gcd_resultant v h 1
  have r2:=actual_gcd_resultant v h (-1)
  change Nat.gcd m ((N:ℤ)-1).natAbs∣R 1 at r1
  change Nat.gcd m ((N:ℤ)-(-1)).natAbs∣R (-1) at r2
  rw [hminus] at r1;rw [hplus] at r2
  have hfac:N^2-1=(N-1)*(N+1):=by
    obtain ⟨u,hu⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hu];simp;ring_nf;omega
  have hb:m/g∣R (-1):=(allocated hm (hfac ▸ paid)).trans r2
  have both:=Nat.mul_dvd_mul r1 hb
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at both
  exact ⟨r1,hb,both⟩

end Ordowski224.Translated
#print axioms Ordowski224.Translated.actual_values
#print axioms Ordowski224.Translated.actual_gcd_resultant
#print axioms Ordowski224.Translated.complete_signed_resultants
