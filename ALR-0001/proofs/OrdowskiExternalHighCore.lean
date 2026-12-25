/-
Apache License 2.0, source from Left to Solve contributors and @ECqwq, with Codex.
Original PR: https://github.com/lefttosolve2/open-math-agents/pull/260607
Pinned source: 02513339b72352ae008b1efbda07abc647469c0a; SHA256 4b992e0f074f04b8dc7e0550452971e601ac5fce2914ba4a7721c765b8c33faa.
Retain original credits. Adapted only module imports, outer namespace,
unused small-prime/mod assumptions in the final target, module boundaries,
and Lean 4.36 deprecated if-lemma names/non-mathematical lint options.
The proof terms/certificate data are preserved.
-/
import OrdowskiExternalHighOrbitCore
import OrdowskiExternalHighSmall

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace OrdowskiExternalHigh
open OeisA224

/-! Relate the high-quotient certificate to the four-prime Ordowski step. -/
namespace OrdowskiHigh
open OeisA224 OrdowskiThree OrdowskiMixed

theorem bounds_list (l : List PrimePower) (four : l.length=4)
    (ord : l.Pairwise (fun v w => v.p<w.p)) {k : ℕ} (high : 256≤k)
    (E : (productN l)^2=k*productA l*(productA l-1)+1) : 256≤productA l ∧ k<1024 := by
  obtain ⟨v,w,x,y,rfl⟩ := List.length_eq_four.mp four
  simp [List.pairwise_cons] at ord
  have vw : v.p<w.p := by grind
  have wx : w.p<x.p := by grind
  have xy : x.p<y.p := by grind
  have res := high_bounds v w x y vw wx xy high (by simpa [productN,productA,mul_assoc] using E)
  simpa [productA,mul_assoc] using res

theorem finish (complete : ∀ k,256≤k → k<1024 → 0<height k → OrdowskiHighOrbit.NoPoint k) :
    ∀ n : ℕ, Odd n → n.primeFactors.card=4 → ∀ k : ℕ,
      n^2=k*OeisA224.a n*(OeisA224.a n-1)+1 → k<256 := by
  intro n odd card k E
  by_contra! high
  obtain ⟨l,four,ord,nv,av⟩ := four_list odd card
  have eqL : (productN l)^2=k*productA l*(productA l-1)+1 := by rwa [nv,av]
  obtain ⟨bl,hi⟩ := bounds_list l four ord high eqL
  have big : 512≤productA l := by
    by_contra! small
    exact small_impossible l four ord (nv ▸ odd) high hi bl small eqL
  have nbig := (list_bounds (B:=3) l (fun t _ => t.lower)).2.2
  rw [four,nv] at nbig
  change 81≤n at nbig
  have bbig : 512≤a n := av ▸ big
  have bn : a n≤n := by
    by_contra! less
    have le := Nat.pow_le_pow_left (show n≤a n-1 by omega) 2
    have mid := Nat.mul_le_mul (show a n-1≤a n by omega) (le_refl (a n-1))
    have more := Nat.le_mul_of_pos_left (a n*(a n-1)) (show 0<k by omega)
    nlinarith only [E,le,mid,more]
  have ns : ¬IsSquare k := by
    rintro ⟨t,ht⟩
    exact OMA.RoughSquares.impossible_square (by omega : 0<n) (by omega : 0<a n)
      (by simpa only [pow_two] using ht.symm) (by omega : 4<k) (by omega)
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using E)
  have bound := height_bound l four ord high hi ns big eqL
  rw [nv] at bound
  have active : 0<height k := by
    by_contra! no
    rw [show height k=0 by omega,pow_zero] at bound
    omega
  have cap : 2*a n-1≤OrdowskiHighOrbit.orbitLimit k :=
    ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ bn)).trans
      ((Nat.mul_le_mul_left 2 bound).trans_eq (pow_succ' (2:ℕ) (height k)).symm)
  have norm : (2*n)^2+k=k*(2*a n-1)^2+4 := by
    zify [show 1≤a n by omega,show 1≤2*a n by omega] at E ⊢
    linear_combination 4*E
  have test := complete k high hi active (2*n) (2*a n-1) (by omega) (by omega) cap norm
  have xp : 2*n%4=2 := by obtain ⟨j,h⟩ := odd; omega
  have yp : (2*a n-1)%2=1 := by omega
  have passed : screen n (a n)=true := by
    simpa [OrdowskiHighOrbit.point,xp,yp,show 1023≤2*a n-1 by omega,show 2*a n-1+1=2*a n by omega] using test
  have failed := screen_false l four ord
  rw [nv,av,passed] at failed
  contradiction
end OrdowskiHigh

end OrdowskiExternalHigh
