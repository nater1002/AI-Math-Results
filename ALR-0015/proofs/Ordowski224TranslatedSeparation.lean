import Ordowski224TranslatedResultants
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! Uniform separation inequalities on integer-spaced genuine simple rows.
The numerical constants do not depend on the locations or number of inputs. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Polynomial
open Polynomial
namespace Ordowski224.Translated
variable {ι:Type*} [Fintype ι]

/-- Pay each exceptional integer position at most once, even as the rank grows. -/
private theorem floor_product (f:ι→ℤ) (inject:Function.Injective f) (E:Finset ℤ)
    (a:ℝ) (ha:0<a) (w:ι→ℝ) (lb:ℤ→ℝ) (hp:∀ j,0<lb j)
    (outside:∀ j,j∉E→a≤lb j) (hW:∀ i,lb (f i)≤w i) :
    a^(Fintype.card ι)*(∏ j∈E,min 1 (lb j/a))≤∏ i,w i := by
  classical
  let S:=Finset.univ.image f
  let P (j:ℤ):ℝ:=min 1 (lb j/a)
  have hP (j:ℤ):0≤P j:=le_min (by norm_num) (div_nonneg (hp j).le ha.le)
  have hs (j:ℤ) (hj:j∉E):P j=1:=by
    apply min_eq_left;exact (one_le_div ha).2 (outside j hj)
  have hE: (∏ j∈E,P j)=∏ j∈S∪E,P j :=
    Finset.prod_subset Finset.subset_union_right (fun j _ hj=>hs j hj)
  have hsum:(∏ j∈E,P j)≤∏ i,P (f i):=by
    rw [hE,←Finset.prod_image inject.injOn]
    exact Finset.prod_le_prod_of_subset_of_le_one₀ Finset.subset_union_left
      (fun j _=>hP j) (fun j _ _=>min_le_left _ _)
  calc
    _ ≤ a^(Fintype.card ι)*(∏ i,P (f i)) := mul_le_mul_of_nonneg_left hsum (pow_nonneg ha.le _)
    _ = ∏ i,a*P (f i) := by rw [Finset.prod_mul_distrib];simp
    _ ≤ ∏ i,w i := by
      apply Finset.prod_le_prod₀ (fun i _=>mul_nonneg ha.le (hP _))
      intro i _
      calc
        _ ≤ a*(lb (f i)/a) := mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
        _ = lb (f i) := by field_simp
        _ ≤ w i := hW i

private def ulb (g:ℤ):ℝ:=if g=0 then 1/4 else if g=1 ∨ g= -1 then 3/4
  else if g=2 ∨ g= -2 then 7/4 else 11/4
private def vlb (g:ℤ):ℝ:=if g=1 ∨ g= -1 then 1/2 else 5/2

private theorem lower_abs_shift (g:ℤ) (m:ℕ) (h:g≤ -(m:ℤ) ∨ (m:ℤ)≤g)
    (e t:ℝ) (he:|e|≤t) : (m:ℝ)-t≤|(g:ℝ)+e| := by
  obtain ⟨h1,h2⟩:=abs_le.mp he
  rcases h with h|h
  · have h':(g:ℝ)≤ -(m:ℝ):=by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)
  · have h':(m:ℝ)≤(g:ℝ):=by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)

private theorem U_one (g:ℤ) (e:ℝ) (he:|e|=1/4) : ulb g≤|(g:ℝ)+e| := by
  by_cases h0:g=0
  · subst g;simp [ulb,he]
  by_cases h1:g=1 ∨ g= -1
  · rw [ulb,ite_eq_right h0,ite_eq_left h1]
    convert lower_abs_shift g 1 (by omega) e _ he.le using 1;norm_num
  by_cases h2:g=2 ∨ g= -2
  · rw [ulb,ite_eq_right h0,ite_eq_right h1,ite_eq_left h2]
    convert lower_abs_shift g 2 (by omega) e _ he.le using 1;norm_num
  · rw [ulb,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    convert lower_abs_shift g 3 (by omega) e _ he.le using 1;norm_num

private theorem V_one (g:ℤ) (hg:Odd g) (e:ℝ) (he:|e|≤1/2) : vlb g≤|(g:ℝ)+e| := by
  obtain ⟨k,hk⟩:=hg
  by_cases h:g=1 ∨ g= -1
  · rw [vlb,ite_eq_left h]
    convert lower_abs_shift g 1 (by omega) e _ he using 1;norm_num
  · rw [vlb,ite_eq_right h]
    convert lower_abs_shift g 3 (by omega) e _ he using 1;norm_num

/-- |U| at either boundary of the quarter interval around any center. -/
theorem U_endpoint_lower (c:ι→ℤ) (inj:Function.Injective c) (i:ι) (e:ℝ) (he:|e|=1/4) :
    (9/64:ℝ)≤|∏ j,(-(c i:ℝ)+e+(c j:ℝ))| ∧
    (6≤Fintype.card ι → (4851/4096:ℝ)≤|∏ j,(-(c i:ℝ)+e+(c j:ℝ))|) := by
  let f (j:ι):ℤ:=c j-c i
  let E:Finset ℤ:={-2,-1,0,1,2}
  let w (j:ι):ℝ:=|-(c i:ℝ)+e+(c j:ℝ)|
  have fi:Function.Injective f:=by intro a b h;apply inj;unfold f at h;omega
  have shape (b:ℝ) (h0:0<b) (h1:b≤11/4) :
      b^(Fintype.card ι)*(∏ g∈E,min 1 (ulb g/b))≤∏ j,w j := by
    apply floor_product f fi E b h0 _ ulb
    · intro g;unfold ulb;split_ifs <;> norm_num
    · intro g hg; simp [E] at hg
      simp [ulb,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2,h1]
    · intro j
      convert U_one (f j) e he using 1;dsimp [w,f];push_cast;ring_nf
  rw [Finset.abs_prod]
  have s:=shape 1 (by norm_num) (by norm_num)
  have l:=shape (11/4) (by norm_num) le_rfl
  norm_num [E,ulb] at s l
  refine ⟨s,fun card=>?_⟩
  have h : (11/4:ℝ)^6≤(11/4:ℝ)^(Fintype.card ι):=pow_le_pow_right₀ (by norm_num) card
  norm_num at h
  change _≤∏ j,w j
  linarith

/-- |V| throughout the quarter interval. The large case already holds at k=4. -/
theorem V_interval_lower (c:ι→ℤ) (inj:Function.Injective c) (i:ι) (e:ℝ) (he:|e|≤1/4) :
    (1/4:ℝ)≤|∏ j,(2*(-(c i:ℝ)+e+(c j:ℝ))-1)| ∧
    (4≤Fintype.card ι → (25/16:ℝ)≤|∏ j,(2*(-(c i:ℝ)+e+(c j:ℝ))-1)|) := by
  let f (j:ι):ℤ:=2*(c j-c i)-1
  let E:Finset ℤ:={-1,1}
  let w (j:ι):ℝ:=|2*(-(c i:ℝ)+e+(c j:ℝ))-1|
  have fi:Function.Injective f:=by intro a b h;apply inj;unfold f at h;omega
  have shape (b:ℝ) (h0:0<b) (h1:b≤5/2) :
      b^(Fintype.card ι)*(∏ g∈E,min 1 (vlb g/b))≤∏ j,w j := by
    apply floor_product f fi E b h0 _ vlb
    · intro g;unfold vlb;split_ifs <;> norm_num
    · intro g hg;simp [E] at hg;simp [vlb,hg.1,hg.2,h1]
    · intro j
      have he':|2*e|≤1/2:=by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)];linarith
      have h:=V_one (f j) ⟨c j-c i-1,by dsimp [f];ring⟩ (2*e) he'
      convert h using 1;dsimp [f,w];push_cast;ring_nf
  rw [Finset.abs_prod]
  have s:=shape 1 (by norm_num) (by norm_num)
  have l:=shape (5/2) (by norm_num) le_rfl
  norm_num [E,vlb] at s l
  refine ⟨s,fun card=>?_⟩
  have h : (5/2:ℝ)^4≤(5/2:ℝ)^(Fintype.card ι):=pow_le_pow_right₀ (by norm_num) card
  norm_num at h
  change _≤∏ j,w j
  linarith

end Ordowski224.Translated
#print axioms Ordowski224.Translated.U_endpoint_lower
#print axioms Ordowski224.Translated.V_interval_lower
