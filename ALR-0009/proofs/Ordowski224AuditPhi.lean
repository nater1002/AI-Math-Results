import Ordowski224Corner
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Ordowski224.Audit

open scoped BigOperators

/-- The squarefree radical, defined from the actual prime factors (not an assumption). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Product of primes at most L. -/
def smallPrimeProduct (L : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range (L+1)).filter Nat.Prime, q

private theorem primeProduct_factorization (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  by_cases hq : q ∈ S
  · rw [ite_eq_left hq, Finset.sum_eq_single q]
    · simp [Nat.Prime.factorization (hS q hq)]
    · intro p hp hpq
      simp [Nat.Prime.factorization (hS p hp), Ne.symm hpq]
    · exact fun h => (h hq).elim
  · rw [ite_eq_right hq]
    apply Finset.sum_eq_zero
    intro p hp
    have hpq : p ≠ q := fun e => hq (e ▸ hp)
    simp [Nat.Prime.factorization (hS p hp), Ne.symm hpq]

private theorem rad_factorization (n q : ℕ) :
    (rad n).factorization q = if q ∈ n.primeFactors then 1 else 0 := by
  exact primeProduct_factorization _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) q

private theorem smallPrimeProduct_factorization {L q : ℕ} (hq : q.Prime) :
    (smallPrimeProduct L).factorization q = if q ≤ L then 1 else 0 := by
  unfold smallPrimeProduct
  rw [primeProduct_factorization _ (fun _ hp => (Finset.mem_filter.mp hp).2)]
  simp [hq]

private theorem rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  exact Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)

private theorem rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

theorem residueCount_bounds {n : ℕ} (hn : 1 < n) :
    2 ≤ residueCount n ∧ residueCount n ≤ n := by
  unfold residueCount
  rw [ite_eq_right (by omega)]
  constructor
  · have hs : ({0,1} : Finset ℕ) ⊆ (Finset.range n).image (fun k => k^2 % n) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hn, by simp [Nat.mod_eq_of_lt hn]⟩
    simpa using Finset.card_le_card hs
  · exact Finset.card_image_le.trans (Finset.card_range n).le

private theorem primeFactor_exponent_pos {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp))

private theorem localPhi_le {n p : ℕ} (hp : p ∈ n.primeFactors) :
    p^(n.factorization p-1)*(p-1) ≤ p^n.factorization p := by
  calc
    _ ≤ p^(n.factorization p-1)*p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = p^n.factorization p := by rw [← pow_succ, Nat.sub_add_cancel (primeFactor_exponent_pos hp)]

private theorem localPhi_pos {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < p^(n.factorization p-1)*(p-1) := by
  have h := Nat.prime_of_mem_primeFactors hp
  exact Nat.mul_pos (pow_pos h.pos _) (Nat.sub_pos_of_lt h.one_lt)

/-- Finite mixed-exponent totient-intersection upper bound.
I contains only actual simple prime factors; every prime of p−1 for p ∈ I is ≤ L.
No abc or asymptotic sieve input. -/
theorem mixed_phi_intersection_bound
    {n K L : ℕ} (hn : 1 < n) (I : Finset ℕ)
    (hI : I ⊆ n.primeFactors)
    (hSimple : ∀ p ∈ I, n.factorization p = 1)
    (hSmooth : ∀ p ∈ I, ∀ q : ℕ, q.Prime → q ∣ p-1 → q ≤ L)
    (heq : n^2-1 = K*residueCount n*(residueCount n-1)) :
    Nat.gcd n.totient (n^2-1) ≤
      K * smallPrimeProduct L *
      (∏ p ∈ n.primeFactors \ I, p^n.factorization p) *
      (residueCount n / rad (residueCount n)) *
      ((residueCount n-1) / rad (residueCount n-1)) := by
  classical
  let A := residueCount n
  let B := A-1
  let S := n.primeFactors
  let f := fun p : ℕ => p^(n.factorization p-1)*(p-1)
  let t := ∏ p ∈ S \ I, f p
  let T := n^2-1
  let G := Nat.gcd n.totient T
  let a := A / rad A
  let b := B / rad B
  let P := smallPrimeProduct L
  have hn0 : n ≠ 0 := by omega
  have hT : 0 < T := by
    dsimp [T]
    have hn2 : 4 ≤ n^2 := by
      simpa [pow_two] using Nat.mul_le_mul (by omega : 2 ≤ n) (by omega : 2 ≤ n)
    omega
  have hA : 2 ≤ A := (residueCount_bounds hn).1
  have hA0 : A ≠ 0 := by omega
  have hB0 : B ≠ 0 := by dsimp [B]; omega
  have hEq : T = K*A*B := heq
  have hK0 : K ≠ 0 := by
    intro hk
    rw [hk, zero_mul, zero_mul] at hEq
    omega
  have hf : ∀ p ∈ S, 0 < f p := fun p hp => localPhi_pos hp
  have ht0 : t ≠ 0 := (Finset.prod_pos fun p hp => hf p (Finset.mem_sdiff.mp hp).1).ne'
  have hP0 : P ≠ 0 := by
    dsimp [P, smallPrimeProduct]
    exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos).ne'
  have ha0 : a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega : 0 < A) (rad_dvd A)) (rad_pos A)).ne'
  have hb0 : b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hB0) (rad_dvd B)) (rad_pos B)).ne'
  have hGφ : G ∣ n.totient := Nat.gcd_dvd_left _ _
  have hGT : G ∣ T := Nat.gcd_dvd_right _ _
  have hG0 : G ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hGT
    exact hT.ne' hGT
  have hφ0 : n.totient ≠ 0 := (Nat.totient_pos.mpr (by omega)).ne'
  have hφ : n.totient = ∏ p ∈ S, f p := Nat.totient_eq_prod_factorization hn0
  have hd : G ∣ K*P*t*a*b := by
    apply (Nat.factorization_prime_le_iff_dvd hG0
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hK0 hP0) ht0) ha0) hb0)).mp
    intro q hq
    have hG1 := (Nat.factorization_le_iff_dvd hG0 hφ0).mpr hGφ q
    have hG2 := (Nat.factorization_le_iff_dvd hG0 hT.ne').mpr hGT q
    have hra :
        a.factorization q = A.factorization q - (if q ∈ A.primeFactors then 1 else 0) := by
      dsimp [a]
      rw [Nat.factorization_div (rad_dvd A), Finsupp.tsub_apply, rad_factorization]
    have hrb :
        b.factorization q = B.factorization q - (if q ∈ B.primeFactors then 1 else 0) := by
      dsimp [b]
      rw [Nat.factorization_div (rad_dvd B), Finsupp.tsub_apply, rad_factorization]
    have hrA := (Nat.factorization_le_iff_dvd (rad_pos A).ne' hA0).mpr (rad_dvd A) q
    have hrB := (Nat.factorization_le_iff_dvd (rad_pos B).ne' hB0).mpr (rad_dvd B) q
    rw [rad_factorization] at hrA hrB
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hK0 hP0) ht0) ha0) hb0,
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero hK0 hP0) ht0) ha0,
      Nat.factorization_mul (mul_ne_zero hK0 hP0) ht0, Nat.factorization_mul hK0 hP0,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      hra, hrb]
    by_cases hqL : q ≤ L
    · have hPQ : P.factorization q = 1 := by
        dsimp [P]
        rw [smallPrimeProduct_factorization hq, ite_eq_left hqL]
      rw [hPQ]
      rw [hEq, Nat.factorization_mul (mul_ne_zero hK0 hA0) hB0,
        Nat.factorization_mul hK0 hA0, Finsupp.add_apply, Finsupp.add_apply] at hG2
      have hdisj : ¬ (q ∈ A.primeFactors ∧ q ∈ B.primeFactors) := by
        rintro ⟨hqA,hqB⟩
        have h := Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hqA) (Nat.dvd_of_mem_primeFactors hqB)
        have hAB : A-B = 1 := by dsimp [B]; omega
        rw [hAB] at h
        exact hq.ne_one (Nat.dvd_one.mp h)
      by_cases hqA : q ∈ A.primeFactors <;> by_cases hqB : q ∈ B.primeFactors
      · exact (hdisj ⟨hqA,hqB⟩).elim
      all_goals (simp [hqA,hqB] at hrA hrB ⊢; omega)
    · have hsmall : ∀ p ∈ I, (f p).factorization q = 0 := by
        intro p hp
        have hnot : ¬q ∣ p-1 := fun h => hqL (hSmooth p hp q hq h)
        have hfp : f p = p-1 := by simp [f, hSimple p hp]
        rw [hfp]
        exact Nat.factorization_eq_zero_of_not_dvd hnot
      have hφQ : n.totient.factorization q = t.factorization q := by
        rw [hφ, Nat.factorization_prod_apply (fun p hp => (hf p hp).ne')]
        dsimp [t]
        rw [Nat.factorization_prod_apply (fun p hp => (hf p (Finset.mem_sdiff.mp hp).1).ne')]
        have hz : ∑ p ∈ I, (f p).factorization q = 0 := Finset.sum_eq_zero hsmall
        have hs := Finset.sum_sdiff (f := fun p => (f p).factorization q) hI
        rw [hz, add_zero] at hs
        exact hs.symm
      rw [hφQ] at hG1
      omega
  have hbd : t ≤ ∏ p ∈ S \ I, p^n.factorization p := by
    exact Finset.prod_le_prod (fun p hp => localPhi_le (Finset.mem_sdiff.mp hp).1)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hK0 hP0) ht0) ha0) hb0)) hd
  change G ≤ K*P*(∏ p ∈ S \ I, p^n.factorization p)*a*b
  exact hle.trans (Nat.mul_le_mul_right b (Nat.mul_le_mul_right a (Nat.mul_le_mul_left (K*P) hbd)))

#print axioms mixed_phi_intersection_bound

end Ordowski224.Audit

