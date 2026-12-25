/-
Compatibility bridge for Apache-2.0 Left to Solve and Markus Pattung
proofs of the low-rank cases of Ordowski's congruence.
The OEIS/224 definition is the existing Formal Conjectures definition
(Copyright 2026 The Formal Conjectures Authors).  Ancestor interface
names are from @HudZah and the Left to Solve reductions.  Their proofs
here are obtained from the already verified AI-Math-Lab lemmas.
-/
import Ordowski224
import Ordowski224PrimePower
import Ordowski224AlignedDivisors
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Zify

set_option autoImplicit false

namespace OeisA224

/-- Exact same finite-set count, including the value at zero. -/
def a (n : ℕ) : ℕ :=
  if n=0 then 1 else ((Finset.range n).image (fun k:ℕ => k^2%n)).card

theorem a_eq_residueCount (n:ℕ) : a n=Ordowski224.residueCount n := rfl

@[simp] theorem a_1 : a 1=1 := by decide
@[simp] theorem a_0 : a 0=1 := rfl

end OeisA224

namespace OMA.RoughSquares
open OeisA224

theorem cleared (p e:ℕ) (hp:p.Prime) (hpo:Odd p) :
    2*(p+1)*a (p^e)=p*p^e+(if Even e then p+2 else 2*p+1) := by
  rw [a_eq_residueCount,Ordowski224.residueCount_odd_prime_power hp hpo]
  rw [pow_succ,mul_comm (p^e) p]

theorem impossible_square {n a t k:ℕ} (hn:0<n) (ha:0<a)
    (hk:t^2=k) (hbig:4<k) (hsmall:k<4*n+5)
    (heq:n^2=a*(a-1)*k+1) : False := by
  have ht:2<t := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hnZ:(0:ℤ)<n := by exact_mod_cast hn
  have haZ:(0:ℤ)<a := by exact_mod_cast ha
  have htZ:(2:ℤ)<t := by exact_mod_cast ht
  have he := congrArg (fun v:ℕ => (v:ℤ)) heq
  push_cast [Nat.cast_sub ha] at he
  have hkZ:(t:ℤ)^2=(k:ℤ) := by exact_mod_cast hk
  have hsmallZ:(k:ℤ)<4*(n:ℤ)+5 := by exact_mod_cast hsmall
  have hgt : (4:ℤ)*(n:ℤ)<(t:ℤ)^2-4 :=
    Ordowski224.square_quotient_bound hnZ haZ htZ (by rw [hkZ]; linear_combination he)
  omega

end OMA.RoughSquares

namespace OMA.R_OeisA224_conjecture_R1_H2_R1

theorem count_coprime {m n:ℕ} (hm:0<m) (hn:0<n) (h:m.Coprime n) :
    OeisA224.a (m*n)=OeisA224.a m*OeisA224.a n := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  simp only [OeisA224.a_eq_residueCount]
  exact Ordowski224.residueCount_mul h

end OMA.R_OeisA224_conjecture_R1_H2_R1

namespace OMA.R_OeisA224_conjecture_R2

theorem card_squares_prime (p:ℕ) (hp:p.Prime) (hp2:p≠2) :
    OeisA224.a p=(p+1)/2 := by
  rw [OeisA224.a_eq_residueCount,Ordowski224.residueCount_odd_prime hp (hp.odd_of_ne_two hp2)]
  have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

end OMA.R_OeisA224_conjecture_R2

#print axioms OeisA224.a_eq_residueCount
#print axioms OMA.RoughSquares.cleared
#print axioms OMA.RoughSquares.impossible_square
#print axioms OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime
#print axioms OMA.R_OeisA224_conjecture_R2.card_squares_prime
