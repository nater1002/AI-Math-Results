import Ordowski224AuditFloor
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option autoImplicit false

namespace Ordowski224.Audit
open scoped BigOperators

section TrueRows

variable {ι : Type*} [DecidableEq ι]

/-- Separate one genuine row from a finite product. -/
private theorem prod_without_row {I : Finset ι} {f : ι → ℕ} {i : ι}
    (hi : i ∈ I) :
    (∏ j ∈ I, f j) = f i * ∏ j ∈ I.erase i, f j := by
  exact (Finset.mul_prod_erase I f hi).symm

private theorem product_row_residue_pos {I : Finset ι} {d x : ι → ℕ}
    {K : ℕ}
    (hd : ∀ i ∈ I, 1 < d i) (hx : ∀ i ∈ I, 1 < x i)
    (heq : (∏ i ∈ I, d i)^2-1 = K*(∏ i ∈ I, x i)*((∏ i ∈ I, x i)-1))
    {i : ι} (hi : i ∈ I) : 0 < d i^2 % x i := by
  let n := ∏ j ∈ I, d j
  let a := ∏ j ∈ I, x j
  have hn0 : 0 < n := Finset.prod_pos (fun j hj => by have := hd j hj; omega)
  have hdi : d i ∣ n := ⟨_, prod_without_row hi⟩
  have hxi : x i ∣ a := ⟨_, prod_without_row hi⟩
  have hxs : x i ∣ n^2-1 := by
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxi K) _
  by_contra! hz
  have hzero : d i^2 % x i = 0 := by omega
  have hxd : x i ∣ d i^2 := Nat.dvd_of_mod_eq_zero hzero
  have hxn : x i ∣ n^2 := hxd.trans (pow_dvd_pow_of_dvd hdi 2)
  have h1 := Nat.dvd_sub hxn hxs
  have hn2 : 1 ≤ n^2 := pow_pos hn0 _
  have he : n^2-(n^2-1)=1 := by omega
  rw [he] at h1
  exact (ne_of_gt (hx i hi)) (Nat.dvd_one.mp h1)

/-- All rows in one exact product, at arbitrary exponents.
The residue subtraction is genuine, so the positive deficit is present
for every row separately; no choice of a different candidate is used. -/
theorem finite_row_floor_ledger {I : Finset ι} {d x : ι → ℕ}
    {K : ℕ} (hI : 1 < I.card)
    (hd : ∀ i ∈ I, 1 < d i) (hx : ∀ i ∈ I, 1 < x i)
    (hxd : ∀ i ∈ I, x i ≤ d i)
    (heq : (∏ i ∈ I, d i)^2-1 = K*(∏ i ∈ I, x i)*((∏ i ∈ I, x i)-1)) :
    let N := ∏ i ∈ I, d i
    let A := ∏ i ∈ I, x i
    let B := A-1
    let T := ∏ i ∈ I, d i^2/x i
    let Y := K*B-T
    0 < Y ∧
    A*Y=N^2-1-∏ i ∈ I, (d i^2-d i^2%x i) ∧
    (∀ i ∈ I, (N/d i)^2-1≤A*Y) ∧
    Nat.gcd B T ∣ Y := by
  dsimp only
  let N := ∏ i ∈ I, d i
  let A := ∏ i ∈ I, x i
  let B := A-1
  let T := ∏ i ∈ I, d i^2/x i
  let F := fun i => d i^2-d i^2%x i
  let Y := K*B-T
  have hNpos : 0 < N := Finset.prod_pos (fun i hi => by have := hd i hi; omega)
  have hApos : 0 < A := Finset.prod_pos (fun i hi => by have := hx i hi; omega)
  have hN2 : 1 ≤ N^2 := pow_pos hNpos _
  have he : N^2=A*(K*B)+1 := by
    change N^2-1=K*A*B at heq
    rw [show K*A*B=A*(K*B) by ring] at heq
    omega
  have hF (i : ι) : x i*(d i^2/x i)=F i := by
    have h := Nat.mod_add_div (d i^2) (x i)
    dsimp [F]
    omega
  have hprod : A*T=∏ i ∈ I, F i := by
    dsimp [A,T]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => hF i)
  have hloss (i : ι) (hi : i ∈ I) :
      A*T+(N/d i)^2≤N^2 := by
    let S := I.erase i
    let M := ∏ j ∈ S, d j
    have hN : N=d i*M := prod_without_row hi
    have hM : N/d i=M := by
      rw [hN,Nat.mul_comm]
      exact Nat.mul_div_cancel _ (by have := hd i hi; omega)
    have hFlt : F i+1≤d i^2 := by
      have hr := product_row_residue_pos hd hx heq hi
      have h := Nat.mod_lt (d i^2) (show 0 < x i by have := hx i hi; omega)
      have hX := hxd i hi
      dsimp [F]
      have : x i ≤ d i^2 := hX.trans (by nlinarith [hd i hi])
      omega
    have hg : (∏ j ∈ S, F j)≤M^2 := by
      dsimp [M]
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod (fun j _ => Nat.sub_le _ _)
    have hprod' : A*T=F i*∏ j ∈ S, F j := by
      rw [hprod,prod_without_row hi]
    rw [hprod',hM,hN,mul_pow]
    calc
      F i*(∏ j ∈ S, F j)+M^2 ≤ F i*M^2+M^2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _
      _ = (F i+1)*M^2 := by ring
      _ ≤ d i^2*M^2 := Nat.mul_le_mul_right _ hFlt
  have hlt : T<K*B := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
    have hS : 0 < (I.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hS
    have hjI := Finset.mem_of_mem_erase hj
    have hN := prod_without_row (f := d) hi
    have hM : N/d i=∏ j ∈ I.erase i, d j := by
      change (∏ j ∈ I,d j)/d i = _
      rw [hN,Nat.mul_comm]
      exact Nat.mul_div_cancel _ (by have := hd i hi; omega)
    have hMpos : 0 < N/d i := by
      rw [hM]
      exact Finset.prod_pos (fun j hj => by have := hd j (Finset.mem_of_mem_erase hj); omega)
    have hjdvd : d j ∣ N/d i := by
      rw [hM]
      exact ⟨_,prod_without_row hj⟩
    have hM2 : 2 ≤ N/d i := (show 2 ≤ d j by have := hd j hjI; omega).trans (Nat.le_of_dvd hMpos hjdvd)
    have hl := hloss i hi
    have hs : 4 ≤ (N/d i)^2 := by nlinarith
    by_contra! hnlt
    have hAT := Nat.mul_le_mul_left A hnlt
    rw [he] at hl
    omega
  have hYpos : 0 < Y := Nat.sub_pos_of_lt hlt
  have hAY : A*Y=N^2-1-∏ i ∈ I, F i := by
    dsimp [Y]
    rw [Nat.mul_sub, hprod, he, Nat.add_sub_cancel]
  have hAledger : A*Y + A*T + 1 = N^2 := by
    rw [he]
    dsimp [Y]
    rw [Nat.mul_sub]
    have hle := Nat.mul_le_mul_left A hlt.le
    omega
  change 0 < Y ∧ A*Y=N^2-1-∏ i ∈ I,F i ∧ (∀ i ∈ I,(N/d i)^2-1≤A*Y) ∧ Nat.gcd B T ∣ Y
  refine ⟨hYpos,hAY,?_,?_⟩
  · intro i hi
    have h := hloss i hi
    omega
  · exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left B T) K) (Nat.gcd_dvd_right B T)

/-- A predecessor product that divides the truncation imposes an exact
shared A-payment relation; it is not a B-return forcing statement. -/
theorem predecessor_payment {A K T Φ : ℕ} (hA : 0 < A)
    (hT : T < K*(A-1)) (hΦ : Φ ∣ T) :
    let B := A-1
    let Y := K*B-T
    let G := Nat.gcd A Φ
    G ∣ Y+K ∧ Nat.gcd Y G = Nat.gcd K G := by
  dsimp only
  let B := A-1
  let Y := K*B-T
  let G := Nat.gcd A Φ
  have hGA : G ∣ A := Nat.gcd_dvd_left _ _
  have hGT : G ∣ T := (Nat.gcd_dvd_right A Φ).trans hΦ
  have hsum : Y+K=K*A-T := by
    dsimp [Y,B]
    rw [Nat.mul_sub, mul_one]
    have h := hT.le
    rw [Nat.mul_sub,mul_one] at h
    have hKA : K ≤ K*A := by
      simpa using Nat.mul_le_mul_left K hA
    omega
  have hpay : G ∣ Y+K := by rw [hsum]; exact Nat.dvd_sub (dvd_mul_of_dvd_right hGA K) hGT
  refine ⟨hpay,Nat.dvd_antisymm ?_ ?_⟩
  · have h1 := Nat.gcd_dvd_left Y G
    have h2 := Nat.gcd_dvd_right Y G
    have hp := h2.trans hpay
    have hd := Nat.dvd_sub hp h1
    rw [Nat.add_sub_cancel_left] at hd
    exact Nat.dvd_gcd hd h2
  · have h1 := Nat.gcd_dvd_left K G
    have h2 := Nat.gcd_dvd_right K G
    have hp := h2.trans hpay
    have hd := Nat.dvd_sub hp h1
    rw [Nat.add_sub_cancel] at hd
    exact Nat.dvd_gcd hd h2

end TrueRows


#print axioms finite_row_floor_ledger
#print axioms predecessor_payment

end Ordowski224.Audit
