import ExponentSwapPermutation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! # One fixed real quotient among all two-depth assignments -/
open scoped BigOperators Classical
namespace Ordowski.Rearrange
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def depth (a b : ℕ) (X : Finset I) (i : I) := if i∈X then b else a

omit [DecidableEq I] in
private theorem exchange_neq (p E F : I→ℕ) (hp : ∀ i,(p i).Prime) (ho : ∀ i,Odd (p i))
    (hpi : Function.Injective p) (he : ∀ i,0<E i) (i j : I) (ij : i≠j) (hne : E i≠E j)
    (hfi : F i=E j) (hfj : F j=E i) (hrest : ∀ k,k≠i→k≠j→F k=E k) :
    quotient (population p E) ≠ quotient (population p F) := by
  have dir (x y : I) (hxy : p x<p y) (hE : E x≠E y) (hx : F x=E y) (hy : F y=E x)
      (hr : ∀ k,k≠x→k≠y→F k=E k) : quotient (population p E)≠quotient (population p F) := by
    rcases lt_or_gt_of_ne hE with h|h
    · exact (strict_exchange p E F hp ho hpi x y hxy (he _) h hx hy hr).ne
    · exact (strict_exchange p F E hp ho hpi x y hxy (hx ▸ he _) (by rwa [hx,hy])
        hy.symm hx.symm (fun k hk₁ hk₂ => (hr k hk₁ hk₂).symm)).ne'
  rcases lt_or_gt_of_ne (hpi.ne ij) with h|h
  · exact dir i j h hne hfi hfj hrest
  · exact dir j i h hne.symm hfj hfi (fun k hkj hki => hrest k hki hkj)

private theorem shadow {S : Finset (Finset I)} {k : ℕ} (hk : ∀ X∈S,X.card=k)
    (unique : ∀ X∈S,∀ Y∈S,∀ i∈X,∀ j∈Y,X.erase i=Y.erase j→X=Y) :
    S.card*k ≤ (Fintype.card I).choose (k-1) := by
  classical
  let T := (Finset.univ : Finset I).powersetCard (k-1)
  let F : (Σ X : ↥S, ↥(X.val)) → ↥T := fun w => ⟨w.1.val.erase w.2.val,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by rw [Finset.card_erase_of_mem w.2.property,hk _ w.1.property]⟩⟩
  have inj : Function.Injective F := by
    rintro ⟨⟨X,hX⟩,⟨i,hi⟩⟩ ⟨⟨Y,hY⟩,⟨j,hj⟩⟩ hf
    have heq : X.erase i=Y.erase j := congrArg Subtype.val hf
    have he:=unique _ hX _ hY _ hi _ hj heq
    subst Y
    have hii : i=j := by
      by_contra hn
      have hh : i∈X.erase j := Finset.mem_erase.mpr ⟨hn,hi⟩
      rw [←heq] at hh
      exact Finset.notMem_erase _ _ hh
    subst j; rfl
  have hh:=Fintype.card_le_of_injective F inj
  have hsum : (∑ X : ↥S,(X.val).card)=S.card*k := by
    calc _ = ∑ _ : ↥S,k := Finset.sum_congr rfl fun X _ => hk _ X.property
         _ = _ := by simp
  calc
    _ = Fintype.card (Σ X : ↥S, ↥(X.val)) := by rw [Fintype.card_sigma,←hsum]; simp only [Fintype.card_coe]
    _ ≤ Fintype.card (↥T) := hh
    _ = _ := by simp [T]

private theorem shadow_price (p : I→ℕ) (hp : ∀ i,(p i).Prime) (ho : ∀ i,Odd (p i))
    (hpi : Function.Injective p) (a b k : ℕ) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (hkp : 0<k) (hkr : k≤Fintype.card I) (K : ℝ) (S : Finset (Finset I))
    (hcard : ∀ X∈S,X.card=k) (hQ : ∀ X∈S,quotient (population p (depth a b X))=K) :
    S.card*(Fintype.card I-k+1) ≤ (Fintype.card I).choose k := by
  classical
  have hh : S.card*k ≤ (Fintype.card I).choose (k-1) := by
    apply shadow hcard
    intro X hX Y hY i hi j hj heq
    by_contra hne
    have ij : i≠j := by
      rintro rfl
      have h:=congrArg (insert i) heq
      simp only [Finset.insert_erase hi,Finset.insert_erase hj] at h
      exact hne h
    have nY : i∉Y := by
      intro hy
      have hm:=Finset.mem_erase.mpr ⟨ij,hy⟩
      rw [←heq] at hm
      exact Finset.notMem_erase _ _ hm
    have nX : j∉X := by
      intro hx
      have hm:=Finset.mem_erase.mpr ⟨ij.symm,hx⟩
      rw [heq] at hm
      exact Finset.notMem_erase _ _ hm
    have hrest (t : I) (ti : t≠i) (tj : t≠j) : t∈X ↔ t∈Y := by
      constructor
      · intro hx
        have hm : t∈X.erase i := Finset.mem_erase.mpr ⟨ti,hx⟩
        rw [heq] at hm
        exact Finset.mem_of_mem_erase hm
      · intro hy
        have hm : t∈Y.erase j := Finset.mem_erase.mpr ⟨tj,hy⟩
        rw [←heq] at hm
        exact Finset.mem_of_mem_erase hm
    apply exchange_neq p (depth a b X) (depth a b Y) hp ho hpi (fun t => by
      unfold depth
      split <;> assumption) i j ij (by simp [depth,hi,nX,hab.symm]) (by simp [depth,nY,nX])
      (by simp [depth,hj,hi]) (fun t ti tj => by simp only [depth,hrest t ti tj])
    rw [hQ _ hX,hQ _ hY]
  let r:=Fintype.card I
  have hch := Nat.choose_succ_right_eq r (k-1)
  rw [show k-1+1=k by omega,show r-(k-1)=r-k+1 by dsimp [r]; omega] at hch
  apply Nat.le_of_mul_le_mul_right (c:=k) _ hkp
  calc
    _ = S.card*k*(r-k+1) := by dsimp [r]; ring
    _ ≤ r.choose (k-1)*(r-k+1) := Nat.mul_le_mul_right _ hh
    _ = _ := hch.symm

/-- For one chosen *real* Q-value, the two-depth layer has size at most
choose(r,k)/(max(k,r-k)+1), with natural division (floor). -/
theorem two_depth_cap (p : I→ℕ) (hp : ∀ i,(p i).Prime) (ho : ∀ i,Odd (p i))
    (hpi : Function.Injective p) (a b k : ℕ) (ha : 0<a) (hab : a<b)
    (hkp : 0<k) (hkr : k<Fintype.card I) (K : ℝ) (S : Finset (Finset I))
    (hcard : ∀ X∈S,X.card=k) (hQ : ∀ X∈S,quotient (population p (depth a b X))=K) :
    S.card ≤ (Fintype.card I).choose k / (max k (Fintype.card I-k)+1) := by
  classical
  let r:=Fintype.card I
  have hb:=ha.trans hab
  have direct:=shadow_price p hp ho hpi a b k ha hb hab.ne hkp hkr.le K S hcard hQ
  let T:=S.image (fun X : Finset I => Xᶜ)
  have hT : T.card=S.card := Finset.card_image_of_injective S compl_injective
  have ct : ∀ X∈T,X.card=r-k := by
    intro X hx
    obtain ⟨Y,hY,rfl⟩:=Finset.mem_image.mp hx
    rw [Finset.card_compl,hcard _ hY]
  have qt : ∀ X∈T,quotient (population p (depth b a X))=K := by
    intro X hx
    obtain ⟨Y,hY,rfl⟩:=Finset.mem_image.mp hx
    have hd : depth b a Yᶜ=depth a b Y := by funext i; by_cases hy:i∈Y <;> simp [depth,hy]
    rw [hd]; exact hQ _ hY
  have dual:=shadow_price p hp ho hpi b a (r-k) hb ha hab.ne.symm (by dsimp [r]; omega)
    (Nat.sub_le ..) K T ct qt
  change T.card*(r-(r-k)+1)≤r.choose (r-k) at dual
  rw [hT,Nat.sub_sub_self hkr.le,Nat.choose_symm hkr.le] at dual
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rcases le_total k (r-k) with h|h
  · rw [max_eq_right h]; exact direct
  · rw [max_eq_left h]; exact dual

#print axioms two_depth_cap
end
end Ordowski.Rearrange
