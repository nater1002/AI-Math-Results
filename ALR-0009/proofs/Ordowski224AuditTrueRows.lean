import Ordowski224AuditRowLedger
import Ordowski224AlignedDivisors

set_option autoImplicit false

namespace Ordowski224.Audit
open scoped BigOperators

/-- At an actual simple odd prime, the floor is exactly twice its predecessor. -/
theorem simple_row_floor {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    p^2/residueCount p=2*(p-1) := by
  let x := residueCount p
  have hxp : 2*x=p+1 := by
    rw [show x=residueCount p by rfl,residueCount_odd_prime hp ho]
    obtain ⟨j,hj⟩ := ho
    omega
  have hp2 := hp.two_le
  have hx : 1 < x := by omega
  have he : p^2=x*(2*(p-1))+1 := by
    have hsub : (p-1)+1=p := by omega
    calc
      p^2 = ((p-1)+1)^2 := by rw [hsub]
      _ = (((p-1)+1)+1)*(p-1)+1 := by ring
      _ = (2*x)*(p-1)+1 := by rw [hsub,hxp]
      _ = x*(2*(p-1))+1 := by ring
  change p^2/x=2*(p-1)
  apply Nat.div_eq_of_lt_le
  · rw [he,mul_comm (2*(p-1)) x]; omega
  · rw [he,show (2*(p-1)+1)*x=x*(2*(p-1))+x by ring]; omega

/-- The original count specialized to all of the true prime-power rows. -/
theorem genuine_all_row_floor_ledger {n K : ℕ} (hn : 1 < n) (ho : Odd n)
    (hr : 1 < n.primeFactors.card)
    (heq : n^2-1 = K*residueCount n*(residueCount n-1)) :
    let d := fun p : ℕ => p^n.factorization p
    let x := fun p : ℕ => residueCount (d p)
    let A := residueCount n
    let B := A-1
    let T := ∏ p ∈ n.primeFactors, d p^2/x p
    let Y := K*B-T
    let Φ := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p=1), (p-1)
    let G := Nat.gcd A Φ
    0 < Y ∧ A*Y=n^2-1-∏ p ∈ n.primeFactors, (d p^2-d p^2%x p) ∧
      (∀ p ∈ n.primeFactors, (n/d p)^2-1≤A*Y) ∧
      Φ ∣ T ∧ G ∣ Y+K ∧ Nat.gcd Y G=Nat.gcd K G ∧ Nat.gcd B T ∣ Y := by
  classical
  dsimp only
  let S := n.primeFactors
  let d := fun p : ℕ => p^n.factorization p
  let x := fun p => residueCount (d p)
  let A := residueCount n
  let B := A-1
  let T := ∏ p ∈ S, d p^2/x p
  let Y := K*B-T
  let I := S.filter (fun p => n.factorization p=1)
  let Φ := ∏ p ∈ I, (p-1)
  let G := Nat.gcd A Φ
  have hn0 : n ≠ 0 := by omega
  have hN : n=∏ p ∈ S,d p := Nat.prod_primeFactors_pow_factorization hn0
  have hA : A=∏ p ∈ S,x p := residueCount_factorization hn0
  have hd (p : ℕ) (hp : p ∈ S) : 1 < d p := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by simpa only [Nat.support_factorization] using hp))
    exact one_lt_pow₀ hp'.one_lt hpos.ne'
  have hx (p : ℕ) (hp : p ∈ S) : 1 < x p := (residueCount_bounds (hd p hp)).1
  have hxd (p : ℕ) (hp : p ∈ S) : x p ≤ d p := (residueCount_bounds (hd p hp)).2
  have he : (∏ p ∈ S,d p)^2-1=K*(∏ p ∈ S,x p)*((∏ p ∈ S,x p)-1) := by
    rw [← hN,← hA]; exact heq
  have hmain := finite_row_floor_ledger hr hd hx hxd he
  dsimp only at hmain
  rw [← hN,← hA] at hmain
  change 0 < Y ∧ A*Y=n^2-1-∏ p ∈ S,(d p^2-d p^2%x p) ∧
    (∀ p ∈ S, (n/d p)^2-1≤A*Y) ∧ _ at hmain
  have hΦT : Φ ∣ T := by
    have hIS : I ⊆ S := Finset.filter_subset _ _
    have hΦI : Φ ∣ ∏ p ∈ I, d p^2/x p := by
      change (∏ p ∈ I,(p-1)) ∣ ∏ p ∈ I,d p^2/x p
      refine Finset.prod_dvd_prod_of_dvd (s:=I) (fun p : ℕ => p-1) (fun p => d p^2/x p) ?_
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have he := (Finset.mem_filter.mp hp).2
      have hp' := Nat.prime_of_mem_primeFactors hpS
      have hodd := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hpS)
      have hpD : d p=p := by simp [d,he]
      rw [hpD,show x p=residueCount p by simp [x,hpD],simple_row_floor hp' hodd]
      exact dvd_mul_left _ _
    exact hΦI.trans ⟨∏ p ∈ S \ I,d p^2/x p,by
      change (∏ p ∈ S,d p^2/x p) = _
      rw [mul_comm]
      exact (Finset.prod_sdiff hIS).symm⟩
  have hT : T<K*B := by
    have h := hmain.1
    dsimp [Y] at h
    exact Nat.sub_pos_iff_lt.mp h
  have hpay := predecessor_payment (show 0 < A by have := residueCount_bounds hn; omega) hT hΦT
  exact ⟨hmain.1,hmain.2.1,hmain.2.2.1,hΦT,hpay.1,hpay.2,hmain.2.2.2⟩

#print axioms simple_row_floor
#print axioms genuine_all_row_floor_ledger

end Ordowski224.Audit
