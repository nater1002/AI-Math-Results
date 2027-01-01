import ExponentSwap
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Fintype.Perm

/-! # Permutation extrema of the actual quotient -/
open scoped BigOperators Classical
namespace Ordowski.Rearrange
noncomputable section
variable {I : Type*} [Fintype I]

def population (p E : I→ℕ) : ℕ := ∏ i,p i^(E i)

theorem strict_exchange (p E F : I→ℕ) (hp : ∀ i,(p i).Prime) (ho : ∀ i,Odd (p i))
    (hpi : Function.Injective p) (i j : I) (hij : p i<p j) (ha : 0<E i) (hx : E i < E j)
    (hi : F i=E j) (hj : F j=E i) (hk : ∀ k, k≠i → k≠j → F k=E k) :
    quotient (population p E) < quotient (population p F) := by
  classical
  have ij : i≠j := fun he => hij.ne (congrArg p he)
  let T := ((Finset.univ : Finset I).erase i).erase j
  let M := ∏ k∈T,p k^(E k)
  have hM : 0<M := Finset.prod_pos (fun k _ => pow_pos (hp k).pos _)
  have no_i (k : I) (h : k∈T) : k≠i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)
  have no_j (k : I) (h : k∈T) : k≠j := Finset.ne_of_mem_erase h
  have hP : M.Coprime (p i) := Nat.coprime_prod_left_iff.mpr (fun k h =>
    ((Nat.coprime_primes (hp k) (hp i)).mpr (hpi.ne (no_i k h))).pow_left _)
  have hQ : M.Coprime (p j) := Nat.coprime_prod_left_iff.mpr (fun k h =>
    ((Nat.coprime_primes (hp k) (hp j)).mpr (hpi.ne (no_j k h))).pow_left _)
  have splitP (z : I→ℕ) : population p z =
      mixedInput (∏ k∈T,p k^(z k)) (p i) (p j) (z i) (z j) := by
    unfold population mixedInput
    have mem : j∈((Finset.univ : Finset I).erase i) := Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ _⟩
    have f1 := Finset.prod_erase_mul (Finset.univ : Finset I) (fun k => p k^(z k)) (Finset.mem_univ i)
    have f2 := Finset.prod_erase_mul ((Finset.univ : Finset I).erase i) (fun k => p k^(z k)) mem
    change (∏ k∈T,p k^(z k))*p j^(z j)=_ at f2
    rw [←f1,←f2]; ring
  have same : (∏ k∈T,p k^(F k))=M := Finset.prod_congr rfl (fun k h => by rw [hk k (no_i k h) (no_j k h)])
  have hh := (true_swap hM (hp i) (hp j) (ho i) (ho j) hP hQ hij (E i) (E j-E i) ha
    (Nat.sub_pos_of_lt hx)).1
  rw [show E i+(E j-E i)=E j by omega] at hh
  rw [splitP E,splitP F,same,hi,hj]
  exact hh

private theorem swap_increasing (p E : Fin r→ℕ) (hp : ∀ i,(p i).Prime) (ho : ∀ i,Odd (p i))
    (hpi : StrictMono p) (hE : ∀ i,0<E i) (i j : Fin r) (hij : i<j) (hx : E i<E j) :
    quotient (population p E) < quotient (population p (E ∘ Equiv.swap i j)) := by
  apply strict_exchange p E (E ∘ Equiv.swap i j) hp ho hpi.injective i j (hpi hij) (hE i) hx
  · simp
  · simp
  · intro k hki hkj; simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem order_if_min (p e : Fin r → ℕ) (hp : ∀ i,(p i).Prime) (ho : ∀ i,Odd (p i))
    (hpi : StrictMono p) (he : ∀ i,0<e i) (σ : Equiv.Perm (Fin r))
    (hmin : ∀ τ : Equiv.Perm (Fin r), quotient (population p (e ∘ σ))≤quotient (population p (e ∘ τ))) :
    Monotone (e ∘ σ) := by
  apply monotone_iff_forall_lt.mpr
  intro i j hij
  by_contra! hbad
  let U := (Equiv.swap i j).trans σ
  have hh := hmin U
  have hlt : quotient (population p (e ∘ U))<quotient (population p (e ∘ σ)) := by
    apply strict_exchange p (e ∘ U) (e ∘ σ) hp ho hpi.injective i j (hpi hij) (he _) (by simpa [U] using hbad)
    · simp [U]
    · simp [U]
    · intro k hki hkj; simp [U,Equiv.swap_apply_of_ne_of_ne hki hkj]
  exact hlt.not_ge hh

private theorem order_if_max (p e : Fin r → ℕ) (hp : ∀ i,(p i).Prime) (ho : ∀ i,Odd (p i))
    (hpi : StrictMono p) (he : ∀ i,0<e i) (σ : Equiv.Perm (Fin r))
    (hmax : ∀ τ : Equiv.Perm (Fin r), quotient (population p (e ∘ τ))≤quotient (population p (e ∘ σ))) :
    Antitone (e ∘ σ) := by
  apply antitone_iff_forall_lt.mpr
  intro i j hij
  by_contra! hbad
  let U := (Equiv.swap i j).trans σ
  have hlt := swap_increasing p (e ∘ σ) hp ho hpi (fun k => he _) i j hij hbad
  exact hlt.not_ge (hmax U)

/-- In the finite permutation orbit, the increasing exponent assignment is
the unique minimizing word, and the decreasing word is the unique maximizer.
Equal exponent values impose no fake uniqueness of the sorting permutation. -/
theorem extrema (p e : Fin r → ℕ) (hp : ∀ i,(p i).Prime) (ho : ∀ i,Odd (p i))
    (hpi : StrictMono p) (he : ∀ i,0<e i) (σ : Equiv.Perm (Fin r)) :
    ((∀ τ : Equiv.Perm (Fin r), quotient (population p (e ∘ σ))≤quotient (population p (e ∘ τ))) ↔
      e ∘ σ = e ∘ Tuple.sort e) ∧
    ((∀ τ : Equiv.Perm (Fin r), quotient (population p (e ∘ τ))≤quotient (population p (e ∘ σ))) ↔
      e ∘ σ = e ∘ Tuple.sortDesc e) := by
  classical
  let q (τ : Equiv.Perm (Fin r)) := quotient (population p (e ∘ τ))
  have hU : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty := ⟨Equiv.refl _,Finset.mem_univ _⟩
  obtain ⟨m,_,hm⟩:=Finset.exists_min_image _ q hU
  obtain ⟨M,_,hM⟩:=Finset.exists_max_image _ q hU
  have hmi (τ) : q m≤q τ := hm τ (Finset.mem_univ _)
  have hma (τ) : q τ≤q M := hM τ (Finset.mem_univ _)
  have hsm := Tuple.unique_monotone (order_if_min p e hp ho hpi he m hmi) (Tuple.monotone_sort e)
  have hsM := Tuple.unique_antitone (order_if_max p e hp ho hpi he M hma) (Tuple.antitone_sortDesc e)
  constructor
  · constructor
    · intro h; exact Tuple.unique_monotone (order_if_min p e hp ho hpi he σ h) (Tuple.monotone_sort e)
    · intro h τ; rw [h,←hsm]; exact hmi τ
  · constructor
    · intro h; exact Tuple.unique_antitone (order_if_max p e hp ho hpi he σ h) (Tuple.antitone_sortDesc e)
    · intro h τ; rw [h,←hsM]; exact hma τ

#print axioms strict_exchange
#print axioms extrema
end
end Ordowski.Rearrange
