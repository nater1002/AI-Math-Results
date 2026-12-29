import Ordowski224AuditPhi

set_option autoImplicit false

namespace Ordowski224.Audit
open scoped BigOperators

/-- A divisor of the actual product of counts cannot also divide N² when
the exact original congruence holds. In particular the block residue is nonzero. -/
private theorem not_dvd_sq_of_endpoint {X n K A : ℕ}
    (hX : 1 < X) (hn : 1 < n) (hXA : X ∣ A)
    (heq : n^2-1 = K*A*(A-1)) : ¬ X ∣ n^2 := by
  intro hh
  have hXS : X ∣ n^2-1 := by
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hXA K) _
  have h := Nat.dvd_sub hh hXS
  have hsub : n^2-(n^2-1) = 1 := by
    have : 1 ≤ n^2 := by nlinarith
    omega
  rw [hsub] at h
  exact (ne_of_gt hX) (Nat.dvd_one.mp h)

private theorem mod_pos_block {D E X C K : ℕ} (hD : 1 < D) (hE : 1 < E)
    (hX : 1 < X) (hC : 1 < C)
    (heq : (D*E)^2-1 = K*(X*C)*(X*C-1)) :
    0 < D^2 % X ∧ 0 < E^2 % C := by
  have hn : 1 < D*E := by
    have hm := Nat.mul_le_mul (by omega : 2 ≤ D) (by omega : 2 ≤ E)
    omega
  constructor
  · by_contra! hz
    have hh : X ∣ D^2 := Nat.dvd_of_mod_eq_zero (by omega)
    have hd : X ∣ (D*E)^2 := by rw [mul_pow]; exact dvd_mul_of_dvd_left hh _
    exact not_dvd_sq_of_endpoint hX hn (dvd_mul_right X C) heq hd
  · by_contra! hz
    have hh : C ∣ E^2 := Nat.dvd_of_mod_eq_zero (by omega)
    have hd : C ∣ (D*E)^2 := by rw [mul_pow]; exact dvd_mul_of_dvd_right hh _
    exact not_dvd_sq_of_endpoint hC hn (dvd_mul_left C X) heq hd

/-- Bare integer rounding sandwich: no external theorem, no assumption about
the two mixed corners. Used by the original-count wrapper below. -/
theorem floor_sandwich {D E X C K : ℕ} (hD : 1 < D) (hE : 1 < E)
    (hX : 1 < X) (hC : 1 < C) (hXD : X ≤ D) (hCE : C ≤ E)
    (heq : (D*E)^2-1 = K*(X*C)*(X*C-1)) :
    let u := D^2/X
    let v := E^2/C
    u*v < K*(X*C-1) ∧ K*(X*C-1) < (u+1)*(v+1) := by
  dsimp
  let u := D^2/X
  let v := E^2/C
  let B := X*C-1
  have hu : 0 < u := by
    apply Nat.div_pos _ (by omega)
    exact hXD.trans (by nlinarith)
  have hv : 0 < v := by
    apply Nat.div_pos _ (by omega)
    exact hCE.trans (by nlinarith)
  have hD2 : 0 < D^2 := pow_pos (by omega) _
  have hE2 : 0 < E^2 := pow_pos (by omega) _
  have hN : 0 < (D*E)^2 := pow_pos (Nat.mul_pos (by omega) (by omega)) _
  have hEq : (D*E)^2 = X*C*(K*B)+1 := by
    have h := heq
    change (D*E)^2-1 = K*(X*C)*B at h
    have hmul : K*(X*C)*B = X*C*(K*B) := by ring
    rw [hmul] at h
    omega
  obtain ⟨hremD,hremE⟩ := mod_pos_block hD hE hX hC heq
  have hd := Nat.mod_add_div (D^2) X
  have he := Nat.mod_add_div (E^2) C
  change D^2 % X + X*u = D^2 at hd
  change E^2 % C + C*v = E^2 at he
  have hdL : X*u+1 ≤ D^2 := by omega
  have heL : C*v+1 ≤ E^2 := by omega
  have hdU : D^2+1 ≤ X*(u+1) := by
    have hr := Nat.mod_lt (D^2) (by omega : 0 < X)
    rw [Nat.mul_succ]
    omega
  have heU : E^2+1 ≤ C*(v+1) := by
    have hr := Nat.mod_lt (E^2) (by omega : 0 < C)
    rw [Nat.mul_succ]
    omega
  have hl : X*C*(u*v)+1 < (D*E)^2 := by
    calc
      _ < (X*u+1)*(C*v+1) := by
        nlinarith only [show 0 < X*u from Nat.mul_pos (by omega) hu, show 0 < C*v from Nat.mul_pos (by omega) hv]
      _ ≤ D^2*E^2 := Nat.mul_le_mul hdL heL
      _ = (D*E)^2 := by ring
  have hU : (D*E)^2 < X*C*((u+1)*(v+1)) := by
    calc
      _ < (D^2+1)*(E^2+1) := by nlinarith only [hD2,hE2]
      _ ≤ (X*(u+1))*(C*(v+1)) := Nat.mul_le_mul hdU heU
      _ = _ := by ring
  rw [hEq] at hl hU
  change u*v < K*B ∧ K*B < (u+1)*(v+1)
  constructor
  · by_contra! h
    have := Nat.mul_le_mul_left (X*C) h
    omega
  · by_contra! h
    have := Nat.mul_le_mul_left (X*C) h
    omega

/-- If a selected corner is not equal to KB, its distance to KB is a
strictly positive natural number smaller than u+v+1. The common B-payment
divides that distance and hence the complementary B-factor satisfies a
strict cross-multiplied lower bound. -/
theorem corner_unpaid_bound {u v K B i j : ℕ}
    (hB : 0 < B) (hl : u*v < K*B) (hh : K*B < (u+1)*(v+1))
    (hi : i ≤ 1) (hj : j ≤ 1) (hnz : K*B ≠ (u+i)*(v+j)) :
    let P := (u+i)*(v+j)
    let g := Nat.gcd B P
    let Y := (K*B-P)+(P-K*B)
    0 < Y ∧ Y < u+v+1 ∧ g ∣ Y ∧
      B < (B/g)*(u+v+1) := by
  dsimp
  let P := (u+i)*(v+j)
  let g := Nat.gcd B P
  let Y := (K*B-P)+(P-K*B)
  have hPL : u*v ≤ P := Nat.mul_le_mul (by omega) (by omega)
  have hPU : P ≤ (u+1)*(v+1) := Nat.mul_le_mul (by omega) (by omega)
  have hspan : (u+1)*(v+1) = u*v+(u+v+1) := by ring
  have hY : 0 < Y ∧ Y < u+v+1 := by
    dsimp [Y]
    omega
  have hgB : g ∣ B := Nat.gcd_dvd_left _ _
  have hgP : g ∣ P := Nat.gcd_dvd_right _ _
  have hgKB : g ∣ K*B := dvd_mul_of_dvd_right hgB _
  have hgY : g ∣ Y := Nat.dvd_add (Nat.dvd_sub hgKB hgP) (Nat.dvd_sub hgP hgKB)
  have hg0 : 0 < g := by
    by_contra! hz
    have hz0 : g = 0 := by omega
    rw [hz0, zero_dvd_iff] at hgB
    omega
  have hgL : g < u+v+1 := (Nat.le_of_dvd hY.1 hgY).trans_lt hY.2
  have hgQ : 0 < B/g := Nat.div_pos (Nat.le_of_dvd hB hgB) hg0
  have hstrict := mul_lt_mul_of_pos_left hgL hgQ
  rw [Nat.div_mul_cancel hgB] at hstrict
  exact ⟨hY.1,hY.2,hgY,hstrict⟩

/-- Full original-count theorem for any coprime nontrivial cut D E.
The diagonal lower/upper corners never equal KB. Mixed corners only get the
unpaid inequality when their inequality to KB is independently established. -/
theorem genuine_two_block_floor_remainders
    {D E K : ℕ} (hD : 1 < D) (hE : 1 < E) (hc : D.Coprime E)
    (heq : (D*E)^2-1 = K*residueCount (D*E)*(residueCount (D*E)-1)) :
    let X := residueCount D
    let C := residueCount E
    let B := residueCount (D*E)-1
    let u := D^2/X
    let v := E^2/C
    u*v < K*B ∧ K*B < (u+1)*(v+1) ∧
    (∀ i j : ℕ, i ≤ 1 → j ≤ 1 → K*B ≠ (u+i)*(v+j) →
      let P := (u+i)*(v+j)
      let g := Nat.gcd B P
      let Y := (K*B-P)+(P-K*B)
      0 < Y ∧ Y < u+v+1 ∧ g ∣ Y ∧ B < (B/g)*(u+v+1)) := by
  dsimp
  let X := residueCount D
  let C := residueCount E
  let B := residueCount (D*E)-1
  let u := D^2/X
  let v := E^2/C
  let _ : NeZero D := ⟨by omega⟩
  let _ : NeZero E := ⟨by omega⟩
  have hx := residueCount_bounds hD
  have hy := residueCount_bounds hE
  have hcount : residueCount (D*E) = X*C := residueCount_mul hc
  have hB : B = X*C-1 := by dsimp [B]; rw [hcount]
  have hBpos : 0 < B := by
    rw [hB]
    have hxc : 4 ≤ X*C := Nat.mul_le_mul hx.1 hy.1
    omega
  rw [hcount] at heq
  have hh := floor_sandwich hD hE (by omega : 1 < X) (by omega : 1 < C)
    hx.2 hy.2 heq
  dsimp at hh
  change u*v < K*(X*C-1) ∧ K*(X*C-1) < (u+1)*(v+1) at hh
  rw [← hB] at hh
  change u*v < K*B ∧ K*B < (u+1)*(v+1) ∧ _
  refine ⟨hh.1,hh.2,?_⟩
  intro i j hi hj hnz
  exact corner_unpaid_bound hBpos hh.1 hh.2 hi hj hnz

#print axioms floor_sandwich
#print axioms corner_unpaid_bound
#print axioms genuine_two_block_floor_remainders

end Ordowski224.Audit

