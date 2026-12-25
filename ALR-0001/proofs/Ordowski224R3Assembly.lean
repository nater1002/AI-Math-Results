import Ordowski224R3Gate
import Ordowski224R3Squarefree
import Ordowski224R3OneCore
import Ordowski224R3MultiCore

/-! Conditional rank-three assembly wrapper; connecting the original residueCount to
the three independently checked arithmetic/certificate branches.
Attribution and source revisions are recorded in references/ordowski224-r3-external.md.
The certificate implementations derive from public Apache-2.0 work;
the wrapper does not assert originality of those prior proofs. -/

namespace Ordowski224

/-- Exact original-count exclusion for every n>1 with exactly three
distinct prime factors, all positive exponents, including even n. -/
theorem three_prime_complete_of_repeated
    (single : R3ExtOne.OneRepeated) (multi : R3Ext.ManyRepeated) {n : ℕ} (hn : 1<n) (hcard : n.primeFactors.card=3) :
    ¬ residueCount n*(residueCount n-1) ∣ n^2-1 := by
  rcases Nat.even_or_odd n with even|odd
  · exact R3Gate.even_no_divisibility hn even
  intro h
  obtain ⟨p,q,r,e,f,g,hp,hq,hr,hp3,hpq,hqr,he,hf,hg,hN,hA⟩ :=
    R3Gate.odd_three_decompose odd hcard
  by_cases hall : e=1 ∧ f=1 ∧ g=1
  · obtain ⟨rfl,rfl,rfl⟩ := hall
    simp only [pow_one] at hN
    have hn2 : 1≤n^2 := pow_pos (show 0<n by omega) _
    have hmod := (Nat.modEq_iff_dvd' hn2).mpr h
    have htest := R3ExtSquare.OrdowskiPrecedents.triple_fails hp hq hr (by omega : p≠2) hpq hqr
    exact htest (by rw [←hN]; exact hmod.symm)
  have hrep : 1<e ∨ 1<f ∨ 1<g := by omega
  obtain ⟨k,hk⟩ := h
  have hn2 : 1≤n^2 := pow_pos (show 0<n by omega) _
  have hEq : n^2=k*residueCount n*(residueCount n-1)+1 := by
    rw [show k*residueCount n*(residueCount n-1)=residueCount n*(residueCount n-1)*k by ring]
    omega
  rw [hA,hN] at hEq
  obtain ⟨hLo,hUp,hns,hp8,hClear⟩ :=
    R3Gate.normalized_repeated_three hp hq hr hp3 hpq hqr he hf hg hrep hEq
  by_cases one : f=1 ∧ g=1 ∨ e=1 ∧ g=1 ∨ e=1 ∧ f=1
  · exact single p q r e f g k hp hq hr hp3 hpq hqr hp8
      he hf hg hrep one hLo hUp hns hClear
  · exact multi p q r e f g k hp hq hr hp3 hpq hqr
      he hf hg one hLo hUp hns hClear

#print axioms three_prime_complete_of_repeated

end Ordowski224
