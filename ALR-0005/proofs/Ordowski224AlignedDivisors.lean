import Ordowski224PrimePower
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Ordowski224

/-- If an aligned divisor of the square count gives n = dt+s,
the complementary consecutive count divides a small polynomial in t. -/
theorem aligned_count_polynomial {n A d u t s : ℤ}
    (hn : n = d*t+s) (hA : A = d*u) (hs : s^2 = 1)
    (h : A-1 ∣ n^2-1) : A-1 ∣ t*(t+2*s*u) := by
  obtain ⟨v,hv⟩ := h
  have he : u*n = A*t+s*u := by rw [hn,hA]; ring
  have hh : (A*t+s*u)^2-u^2 = (A-1)*(v*u^2) := by
    rw [← he]
    linear_combination (u^2)*hv
  refine ⟨v*u^2-t*((A+1)*t+2*s*u),?_⟩
  linear_combination hh-u^2*hs

theorem aligned_predecessor_polynomial {n A d u t s : ℤ}
    (hn : n = d*t+s) (hA : A-1 = d*u) (hs : s^2 = 1)
    (h : A ∣ n^2-1) : A ∣ t*(t-2*s*u) := by
  obtain ⟨v,hv⟩ := h
  have he : u*n = (A-1)*t+s*u := by rw [hn,hA]; ring
  have hh : ((A-1)*t+s*u)^2-u^2 = A*(v*u^2) := by
    rw [← he]
    linear_combination (u^2)*hv
  refine ⟨v*u^2-t*((A-2)*t+2*s*u),?_⟩
  linear_combination hh-u^2*hs

/-- Two signed factorizations of consecutive square counts give a pair of
integer quadratic forms whose product is only K - 4. -/
theorem paired_determinant {n A a b c d u v K : ℤ}
    (hA : a*b = A) (hB : c*d = A-1)
    (hm : u*a*c = n-1) (hp : v*b*d = n+1) (hK : u*v = K)
    (heq : n^2-1 = K*A*(A-1)) :
    (u*a^2-v*d^2)*(v*b^2-u*c^2) = K-4 := by
  linear_combination
    (u*v)*(a*b+A)*hA + (u*v)*(c*d+A-1)*hB -
    (u*a*c+n-1)*hm - (v*b*d+n+1)*hp +
    (A^2+(A-1)^2)*hK - 2*heq

/-- No prime can divide two consecutive numbers. -/
private theorem prime_not_dvd_both_succ {p a : ℕ} (hp : p.Prime) :
    ¬ (p ∣ a ∧ p ∣ a+1) := by
  rintro ⟨h,h'⟩
  have hd := Nat.dvd_sub h' h
  have ho : p ∣ 1 := by simpa using hd
  exact hp.ne_one (Nat.dvd_one.mp ho)

private theorem prime_power_at_one_side {p e a b : ℕ} (hp : p.Prime)
    (hx : ¬p ∣ a ∨ ¬p ∣ b) (h : p^e ∣ a*b) : p^e ∣ a ∨ p^e ∣ b := by
  rcases hx with hx|hx
  · exact Or.inr (((Nat.Prime.coprime_iff_not_dvd hp).mpr hx).pow_left e |>.dvd_of_dvd_mul_left h)
  · exact Or.inl (((Nat.Prime.coprime_iff_not_dvd hp).mpr hx).pow_left e |>.dvd_of_dvd_mul_right h)

/-- A prime power dividing n²-1 has a full aligned factor for odd prime bases.
For base two, dropping one factor of two suffices. -/
theorem aligned_prime_power {n D : ℕ} (hn : Odd n) (hD : IsPrimePow D)
    (h : D ∣ (n-1)*(n+1)) :
    ∃ d u, 0 < d ∧ D = d*u ∧ (u = 1 ∨ (u = 2 ∧ ∃ e, D = 2^e)) ∧
      (d ∣ n-1 ∨ d ∣ n+1) := by
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff D).mp hD
  by_cases hp2 : p = 2
  · subst p
    cases e with
    | zero => omega
    | succ k =>
      refine ⟨2^k,2,pow_pos (by decide) _,pow_succ _ _,Or.inr ⟨rfl,_,rfl⟩,?_⟩
      cases k with
      | zero => exact Or.inl (by simp)
      | succ j =>
        obtain ⟨x,hx⟩ := hn
        have hm : n-1 = 2*x := by omega
        have hp' : n+1 = 2*(x+1) := by omega
        have hd : 4*2^j ∣ 4*(x*(x+1)) := by
          rw [hm,hp'] at h
          convert h using 1 <;> ring
        have hh : 2^j ∣ x*(x+1) := Nat.dvd_of_mul_dvd_mul_left (by decide) hd
        have hc : ¬2 ∣ x ∨ ¬2 ∣ x+1 := by
          by_contra! hc
          exact prime_not_dvd_both_succ Nat.prime_two hc
        rcases prime_power_at_one_side Nat.prime_two hc hh with hl|hr
        · exact Or.inl (by rw [hm,pow_succ']; exact Nat.mul_dvd_mul_left 2 hl)
        · exact Or.inr (by rw [hp',pow_succ']; exact Nat.mul_dvd_mul_left 2 hr)
  · have hn1 : 1 ≤ n := by obtain ⟨x,hx⟩ := hn; omega
    have hc : ¬p ∣ n-1 ∨ ¬p ∣ n+1 := by
      by_contra! hh
      have hdd := Nat.dvd_sub hh.2 hh.1
      have heq : n+1-(n-1) = 2 := by omega
      rw [heq] at hdd
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdd |>.resolve_left hp.ne_one)
    exact ⟨p^e,1,pow_pos hp.pos _,by simp,Or.inl rfl,prime_power_at_one_side hp hc h⟩

private theorem count_prod_coprime {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    (hpos : ∀ p ∈ S, 0 < f p)
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (f x).Coprime (f y)) :
    residueCount (∏ p ∈ S, f p) = ∏ p ∈ S, residueCount (f p) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    decide +kernel
  | insert p S hp ih =>
    have ha : 0 < f p := hpos p (by simp)
    have hall : ∀ x ∈ S, 0 < f x := fun x hx => hpos x (Finset.mem_insert_of_mem hx)
    have hb : 0 < ∏ x ∈ S, f x := Finset.prod_pos hall
    let _ : NeZero (f p) := ⟨ha.ne'⟩
    let _ : NeZero (∏ x ∈ S, f x) := ⟨hb.ne'⟩
    have hc : (f p).Coprime (∏ x ∈ S, f x) := Nat.Coprime.prod_right fun x hx =>
      hcop p (by simp) x (Finset.mem_insert_of_mem hx) (by
        intro he; exact hp (he ▸ hx))
    rw [Finset.prod_insert hp,Finset.prod_insert hp,residueCount_mul hc]
    rw [ih hall fun x hx y hy he => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) he]

theorem residueCount_factorization {n : ℕ} (hn : n ≠ 0) :
    residueCount n = ∏ p ∈ n.primeFactors, residueCount (p^n.factorization p) := by
  rw [show residueCount n = residueCount (∏ p ∈ n.primeFactors, p^n.factorization p) by
    rw [← Nat.prod_primeFactors_pow_factorization hn]]
  apply count_prod_coprime
  · exact fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · exact fun p hp q hq hpq => (((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow_left _).pow_right _

#print axioms aligned_count_polynomial
#print axioms aligned_predecessor_polynomial
#print axioms paired_determinant
#print axioms aligned_prime_power
#print axioms residueCount_factorization

end Ordowski224
