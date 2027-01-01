import Ordowski224PrimePower
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! # A joint receipt for two genuine daughters of one exact mother
The right side is an lcm, not a product, and every full prime power is routed
according to its two actual daughter count ports. There is no assumption that
either daughter satisfies a complete Ordowski divisibility statement. -/

namespace Ordowski224.Daughters

def receipt (M C : ℤ) : ℕ := Int.gcd (M^2-1) (C*(C-1))
def obstruction (M C K : ℤ) : ℤ := M^2*(C^2+K*(1-C))-C^2

private theorem port_choice {p : ℕ} (hp : p.Prime) (j : ℕ) (t : ℤ)
    (hh : (p:ℤ)^j ∣ t*(t-1)) : (p:ℤ)^j∣t ∨ (p:ℤ)^j∣t-1 := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  by_cases h : (p:ℤ)∣t
  · left
    apply hpr.pow_dvd_of_dvd_mul_right j _ hh
    intro hg
    have hh := dvd_sub h hg
    apply hpr.not_dvd_one
    convert hh using 1;ring
  · exact Or.inr (hpr.pow_dvd_of_dvd_mul_left j h hh)

private theorem eq_one {D x : ℤ} (h : D∣x-1) : x≡1 [ZMOD D] := (Int.modEq_iff_dvd.mpr h).symm

private theorem layer_split {p j : ℕ} (hp : p.Prime) {M P Q C X Y K : ℤ}
    (hex : (M*P*Q)^2=1+K*(C*X*Y)*(C*X*Y-1))
    (hmp : (p:ℤ)^j∣(M*P)^2-1) (hmq : (p:ℤ)^j∣(M*Q)^2-1)
    (hcx : (p:ℤ)^j∣(C*X)*(C*X-1)) (hcy : (p:ℤ)^j∣(C*Y)*(C*Y-1)) :
    (p:ℤ)^j∣M^2-1 ∨ (p:ℤ)^j∣obstruction M C K := by
  let D := (p:ℤ)^j
  let N := M*P*Q
  let A := C*X*Y
  have hprod : M^2*N^2≡1 [ZMOD D] := by
    convert (eq_one hmp).mul (eq_one hmq) using 1 <;> dsimp [N]; ring
  have ifmain (hA : D∣A) : D∣M^2-1 := by
    have hnew : D∣N^2-1 := by
      have h' := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hA K) (A-1)
      change N^2=1+K*A*(A-1) at hex
      simpa [hex] using h'
    have hm1 : M^2≡1 [ZMOD D] := by
      calc
        _ = M^2*1 := by ring
        _ ≡ M^2*N^2 [ZMOD D] := (eq_one hnew).symm.mul_left _
        _ ≡ _ [ZMOD D] := hprod
    exact Int.modEq_iff_dvd.mp hm1.symm
  rcases port_choice hp j _ hcx with h₁|h₁
  · exact Or.inl (ifmain (dvd_mul_of_dvd_left h₁ _))
  rcases port_choice hp j _ hcy with h₂|h₂
  · apply Or.inl
    apply ifmain
    convert dvd_mul_of_dvd_left h₂ X using 1;dsimp [A];ring
  right
  have hca : C*A≡1 [ZMOD D] := by
    convert (eq_one h₁).mul (eq_one h₂) using 1 <;> dsimp [A]; ring
  have hh : C^2*N^2≡C^2+K*(1-C) [ZMOD D] := by
    calc
      _ = C^2+K*(C*A)*(C*A-C) := by
        change N^2=1+K*A*(A-1) at hex
        rw [hex];ring
      _ ≡ C^2+K*1*(1-C) [ZMOD D] :=
        ((hca.mul_left K).mul (hca.sub_right C)).add_left _
      _ = _ := by ring
  have hR : M^2*(C^2+K*(1-C)) ≡ C^2 [ZMOD D] := by
    calc
      _ ≡ M^2*(C^2*N^2) [ZMOD D] := hh.symm.mul_left _
      _ = C^2*(M^2*N^2) := by ring
      _ ≡ C^2*1 [ZMOD D] := hprod.mul_left _
      _ = _ := by ring
  exact Int.modEq_iff_dvd.mp hR.symm

theorem three_block_receipt {M P Q C X Y K : ℤ} (hm : 1<M)
    (hex : (M*P*Q)^2=1+K*(C*X*Y)*(C*X*Y-1)) :
    (receipt (M*P) (C*X)).gcd (receipt (M*Q) (C*Y)) ∣
        (M^2-1).natAbs.lcm (obstruction M C K).natAbs ∧ obstruction M C K≠0 := by
  constructor
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p j hp hd
    have hl := hd.trans (Nat.gcd_dvd_left _ _)
    have hr := hd.trans (Nat.gcd_dvd_right _ _)
    have hl' : (p:ℤ)^j∣(receipt (M*P) (C*X):ℤ) := by exact_mod_cast hl
    have hr' : (p:ℤ)^j∣(receipt (M*Q) (C*Y):ℤ) := by exact_mod_cast hr
    rcases layer_split hp hex (hl'.trans (Int.gcd_dvd_left _ _)) (hr'.trans (Int.gcd_dvd_left _ _))
      (hl'.trans (Int.gcd_dvd_right _ _)) (hr'.trans (Int.gcd_dvd_right _ _)) with hl|hr
    · apply dvd_trans ?_ (Nat.dvd_lcm_left _ _)
      simpa using Int.natAbs_dvd_natAbs.mpr hl
    · apply dvd_trans ?_ (Nat.dvd_lcm_right _ _)
      simpa using Int.natAbs_dvd_natAbs.mpr hr
  · have hmc : IsCoprime M C := by
      refine ⟨M*P^2*Q^2,-K*X*Y*(C*X*Y-1),?_⟩
      linear_combination hex
    intro h
    have hdiv : M∣C^2 := by
      refine ⟨M*(C^2+K*(1-C)),?_⟩
      unfold obstruction at h;linear_combination -h
    have hunit := (hmc.pow_right (n:=2)).isUnit_of_dvd hdiv
    have := Int.eq_one_of_dvd_one (by omega : 0≤M) hunit.dvd
    omega

/-- This is the public-facing actual-count specialization: M,P,Q are three
positive pairwise-coprime complete input blocks; the three counts used are
the actual finite-set count of squares (zero included) on MP,MQ,MPQ. -/
theorem actual_three_block_receipt {m p q : ℕ} (hm : 1<m) (hp : 0<p) (hq : 0<q)
    (h₁ : m.Coprime p) (h₂ : m.Coprime q) (h₃ : p.Coprime q) (K : ℤ)
    (hex : (m*p*q:ℕ)^2 = 1+K*(residueCount (m*p*q):ℤ)*((residueCount (m*p*q):ℤ)-1)) :
    (receipt (m*p:ℕ) (residueCount (m*p))).gcd (receipt (m*q:ℕ) (residueCount (m*q))) ∣
    (((m:ℤ)^2-1).natAbs.lcm (obstruction m (residueCount m) K).natAbs) ∧
      obstruction m (residueCount m) K≠0 := by
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero p := ⟨hp.ne'⟩
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero (m*p) := ⟨Nat.mul_ne_zero (by omega) hp.ne'⟩
  have hmp := residueCount_mul h₁
  have hmq := residueCount_mul h₂
  have hfull := residueCount_mul (h₂.mul_left h₃)
  rw [hfull,hmp] at hex
  rw [hmp,hmq]
  push_cast at hex ⊢
  exact three_block_receipt (by exact_mod_cast hm) hex

#print axioms actual_three_block_receipt
end Ordowski224.Daughters
