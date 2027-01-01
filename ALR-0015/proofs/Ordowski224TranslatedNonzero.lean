import Ordowski224TranslatedSeparation

/-! Uniform nonvanishing for every distinct integer translate profile of simple rows.
The two resultants have no root in common because every root of the count
polynomial lies in its own real quarter interval. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Polynomial
open Polynomial
namespace Ordowski224.Translated
variable {ι:Type*} [Fintype ι]

private def UU (c:ι→ℤ) (x:ℝ):ℝ:=∏ j,(x+(c j:ℝ))
private def VV (c:ι→ℤ) (x:ℝ):ℝ:=∏ j,(2*(x+(c j:ℝ))-1)
private def loc (c:ι→ℤ) (i:ι):ℝ:= -(c i:ℝ)

private theorem cross_strict (c:ι→ℤ) (inj:Function.Injective c) (i:ι) :
    UU c (loc c i-1/4)*UU c (loc c i+1/4)<0 := by
  classical
  let f (j:ι):ℝ:=(loc c i-1/4+(c j:ℝ))*(loc c i+1/4+(c j:ℝ))
  change (∏ j,(loc c i-1/4+(c j:ℝ)))*(∏ j,(loc c i+1/4+(c j:ℝ)))<0
  rw [←Finset.prod_mul_distrib]
  change ∏ j,f j < 0
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply mul_neg_of_neg_of_pos
  · dsimp [f,loc];ring_nf;norm_num
  · apply Finset.prod_pos
    intro j hj
    have ne:c j≠c i:=fun h=>(Finset.mem_erase.mp hj).1 (inj h)
    have hs:c j+1 ≤ c i ∨ c i+1 ≤ c j := by omega
    rcases hs with h|h
    · have h':(c j:ℝ)+1 ≤ (c i:ℝ):=by exact_mod_cast h
      exact mul_pos_of_neg_of_neg (by dsimp [loc];linarith) (by dsimp [loc];linarith)
    · have h':(c i:ℝ)+1 ≤ (c j:ℝ):=by exact_mod_cast h
      exact mul_pos (by dsimp [loc];linarith) (by dsimp [loc];linarith)

private theorem UF (c:ι→ℤ) (inj:Function.Injective c) (i:ι)
    (C₀ M:ℝ) (hc:1≤C₀) (ok:6≤Fintype.card ι ∨ (8≤C₀ ∧ 5≤M))
    (e:ℝ) (he:|e|=1/4) : 1<C₀*|UU c (loc c i+e)| := by
  obtain ⟨h₁,h₂⟩:=U_endpoint_lower c inj i e he
  change (9/64:ℝ)≤|UU c (loc c i+e)| at h₁
  rcases ok with hk|hcm
  · specialize h₂ hk;change (4851/4096:ℝ)≤|UU c (loc c i+e)| at h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (abs_nonneg (UU c (loc c i+e)))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hcm.1) (abs_nonneg (UU c (loc c i+e)))]

private theorem VG (c:ι→ℤ) (inj:Function.Injective c) (i:ι)
    (C₀ M:ℝ) (hm:1≤M) (ok:6≤Fintype.card ι ∨ (8≤C₀ ∧ 5≤M))
    (e:ℝ) (he:|e|≤1/4) : 1<M*|VV c (loc c i+e)| := by
  obtain ⟨h₁,h₂⟩:=V_interval_lower c inj i e he
  change (1/4:ℝ)≤|VV c (loc c i+e)| at h₁
  rcases ok with hk|hcm
  · specialize h₂ (by omega);change (25/16:ℝ)≤|VV c (loc c i+e)| at h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (abs_nonneg (VV c (loc c i+e)))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hcm.2) (abs_nonneg (VV c (loc c i+e)))]

private theorem sep_root (c:ι→ℤ) (inj:Function.Injective c) (i:ι)
    (C₀ M h:ℝ) (hc:1≤C₀) (hh:|h|≤1)
    (ok:6≤Fintype.card ι ∨ (8≤C₀ ∧ 5≤M)) :
    ∃ z:ℝ, z∈Set.Icc (loc c i-1/4) (loc c i+1/4) ∧
    (F (fun i=>(c i:ℝ)) C₀ h).IsRoot z := by
  let l:=loc c i-1/4
  let u:=loc c i+1/4
  let f:=F (fun i=>(c i:ℝ)) C₀ h
  have hf (x:ℝ):f.eval x=C₀*UU c x-h:=F_eval _ _ _ _
  have hl : 1<C₀*|UU c l|:=by
    simpa [l,sub_eq_add_neg] using UF c inj i C₀ M hc ok (-(1/4)) (by norm_num)
  have hu : 1<C₀*|UU c u|:=UF c inj i C₀ M hc ok _ (by norm_num)
  obtain ⟨hh1,hh2⟩:=abs_le.mp hh
  have hneg : UU c l*UU c u<0:=cross_strict c inj i
  have hlu:l≤u:=by dsimp [l,u];linarith
  rcases mul_neg_iff.mp hneg with ⟨hlp,hun⟩|⟨hln,hup⟩
  · rw [abs_of_pos hlp] at hl;rw [abs_of_neg hun] at hu
    exact intermediate_value_Icc' hlu f.continuousOn (show 0∈Set.Icc (f.eval u) (f.eval l) by
      rw [hf,hf];constructor <;> linarith)
  · rw [abs_of_neg hln] at hl;rw [abs_of_pos hup] at hu
    exact intermediate_value_Icc hlu f.continuousOn (show 0∈Set.Icc (f.eval l) (f.eval u) by
      rw [hf,hf];constructor <;> linarith)

private theorem real_resultant [Nonempty ι] (c:ι→ℤ) (inj:Function.Injective c)
    (C₀ M h s:ℝ) (hc:1≤C₀) (hm:1≤M) (hh:|h|≤1) (hs:|s|≤1)
    (ok:6≤Fintype.card ι ∨ (8≤C₀ ∧ 5≤M)) :
    (F (fun i=>(c i:ℝ)) C₀ h).resultant (G (fun i=>(c i:ℝ)) M s)≠0 := by
  classical
  let f:=F (fun i=>(c i:ℝ)) C₀ h
  let g:=G (fun i=>(c i:ℝ)) M s
  change f.resultant g≠0
  have deg:f.natDegree=Fintype.card ι:=F_degree _ _ _ (by linarith)
  have hf:f≠0:=fun h=>by rw [h,natDegree_zero] at deg;exact Fintype.card_ne_zero deg.symm
  choose z hz hF using fun i=>sep_root c inj i C₀ M h hc hh ok
  have hz' (i:ι):loc c i-1/4≤z i ∧ z i≤loc c i+1/4:=hz i
  have injZ:Function.Injective z:=by
    intro a b hab;apply inj
    by_contra hn
    have alt:c a+1≤c b ∨ c b+1≤c a := by omega
    obtain ⟨ha1,ha2⟩:=hz' a;obtain ⟨hb1,hb2⟩:=hz' b
    dsimp [loc] at ha1 ha2 hb1 hb2
    rcases alt with h|h
    · have h':(c a:ℝ)+1≤(c b:ℝ):=by exact_mod_cast h
      linarith
    · have h':(c b:ℝ)+1≤(c a:ℝ):=by exact_mod_cast h
      linarith
  let S:=Finset.univ.image z
  have sub:S⊆f.roots.toFinset:=by
    rintro x hx;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hf).2 (hF i))
  have cardS:S.card=Fintype.card ι:=by dsimp [S];rw [Finset.card_image_of_injective _ injZ,Finset.card_univ]
  have rootsCard:f.roots.card=f.natDegree:=le_antisymm (card_roots' _) (by
    rw [deg,←cardS];exact (Finset.card_le_card sub).trans (Multiset.toFinset_card_le _))
  have eqS : S=f.roots.toFinset:=Finset.eq_of_subset_of_card_le sub (by
    rw [cardS,←deg,←rootsCard];exact Multiset.toFinset_card_le _)
  have hg (i:ι) : g.eval (z i)≠0 := by
    let e:=z i-loc c i
    have he:|e|≤1/4:=by obtain ⟨h₁,h₂⟩:=hz' i;apply abs_le.mpr;dsimp [e];constructor <;> linarith
    have hw:=VG c inj i C₀ M hm ok e he
    have hzloc:loc c i+e=z i:=by dsimp [e];ring
    rw [hzloc] at hw
    have ev:g.eval (z i)=M*VV c (z i)-s:=G_eval _ _ _ _
    intro hv
    have hzs:M*VV c (z i)=s:=by linarith
    have hA:=congrArg abs hzs
    rw [abs_mul,abs_of_pos (by linarith : 0<M)] at hA
    linarith
  rw [resultant_eq_prod_eval f g _ le_rfl (splits_iff_card_roots.2 rootsCard)]
  apply mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
  apply Multiset.prod_ne_zero
  intro hzero;obtain ⟨x,hx,he⟩:=Multiset.mem_map.mp hzero
  have hm':x∈S:=eqS ▸ Multiset.mem_toFinset.2 hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hm'
  exact hg i he

/-- Both actual signed certificates are nonzero uniformly in all integer
positions for k≥6, or for any k≥1 if C≥8,M≥5. h=0 and h=1 included. -/
theorem translate_resultant_nonzero [Nonempty ι] (c:ι→ℤ) (inj:Function.Injective c)
    (C₀ M h s:ℤ) (hc:1≤C₀) (hm:1≤M) (hh:|h|≤1) (hs:|s|≤1)
    (ok:6≤Fintype.card ι ∨ (8≤C₀ ∧ 5≤M)) :
    (F c C₀ h).resultant (G c M s)≠0 := by
  let φ:=Int.castRingHom ℝ
  have φinj:Function.Injective φ:=Int.cast_injective
  let f:=F c C₀ h
  let g:=G c M s
  have mapf : f.map φ=F (fun i=>(c i:ℝ)) (C₀:ℝ) (h:ℝ) := by
    simp [f,F,U,Polynomial.map_prod,φ]
  have mapg : g.map φ=G (fun i=>(c i:ℝ)) (M:ℝ) (s:ℝ) := by
    simp [g,G,V,Polynomial.map_prod,φ]
  have hreal:=real_resultant c inj (C₀:ℝ) (M:ℝ) (h:ℝ) (s:ℝ) (by exact_mod_cast hc)
    (by exact_mod_cast hm) (by exact_mod_cast hh) (by exact_mod_cast hs) (by
      rcases ok with h | ⟨h,h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨by exact_mod_cast h,by exact_mod_cast h'⟩)
  rw [←mapf,←mapg,natDegree_map_eq_of_injective φinj,natDegree_map_eq_of_injective φinj,
    resultant_map_map] at hreal
  exact fun h0=>hreal (by rw [show f.resultant g=0 from h0,map_zero])

/-- A single nonzero (translate-independent) denominator bounds an actually fully
paid count.  The input, count, sign shares and both resultants are the same as in
the arithmetic theorem; h=0 is A and h=1 is its predecessor. -/
theorem actual_translate_ceiling [Nonempty ι] {M:ℕ} {p:ι→ℕ} {t:ℤ} {c:ι→ℤ}
    (v:SimpleInput M p t c) (h:ℤ) (hh:|h|≤1)
    (ok:6≤Fintype.card ι ∨ (8≤residueCount M ∧ 5≤M))
    (hm:0<((residueCount (n M p):ℤ)-h).natAbs)
    (paid:((residueCount (n M p):ℤ)-h).natAbs∣(n M p)^2-1) :
    let R:=fun s:ℤ=>((F c (residueCount M:ℤ) h).resultant (G c (M:ℤ) s)).natAbs
    0<R 1*R (-1) ∧ ((residueCount (n M p):ℤ)-h).natAbs≤R 1*R (-1) := by
  have ci:Function.Injective c:=by
    intro i j he;apply v.distinct; have a:=v.translate i;have b:=v.translate j; omega
  have ok':6≤Fintype.card ι ∨ (8≤(residueCount M:ℤ) ∧ 5≤(M:ℤ)) := by
    rcases ok with x|⟨a,b⟩
    · exact Or.inl x
    · exact Or.inr ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  have phase (s:ℤ) (hs:|s|≤1):0<((F c (residueCount M:ℤ) h).resultant (G c (M:ℤ) s)).natAbs:=
    Int.natAbs_pos.mpr (translate_resultant_nonzero c ci _ _ h s
      (by exact_mod_cast residueCount_pos M) (by exact_mod_cast v.core) hh hs ok')
  have pos:=Nat.mul_pos (phase 1 (by norm_num)) (phase (-1) (by norm_num))
  exact ⟨pos,Nat.le_of_dvd pos (complete_signed_resultants v h hm paid).2.2⟩

end Ordowski224.Translated
#print axioms Ordowski224.Translated.translate_resultant_nonzero
#print axioms Ordowski224.Translated.actual_translate_ceiling
