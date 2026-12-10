import Ordowski224PrimePowerCounts

set_option autoImplicit false

namespace Ordowski224

open scoped BigOperators

def fastPrimePowerCount (p e : ℕ) : ℕ :=
  (p^(e+1)+(if Even e then p+2 else 2*p+1))/(2*(p+1))

def fastSquareCount (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, fastPrimePowerCount p (n.factorization p)

theorem fastSquareCount_eq {n : ℕ} (hn : n ≠ 0) (ho : Odd n) :
    fastSquareCount n = residueCount n := by
  rw [residueCount_factorization hn]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hodd := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp)
  unfold fastPrimePowerCount
  rw [← residueCount_odd_prime_power hp' hodd]
  simp

private def testSign (neg : Bool) : ℤ := if neg then -1 else 1

private def reconstructedCount (predSide : Bool) (other : ℕ) : ℕ :=
  if predSide then other else other+1

private def reconstructedSide (predSide : Bool) (other : ℕ) : ℕ :=
  if predSide then other-1 else other+1

private def reconstructedN (t u : ℕ) (neg predSide : Bool) (other : ℕ) : ℕ :=
  (((reconstructedSide predSide other/u*t:ℕ):ℤ)+testSign neg).toNat

private def modulusCandidatePassed (t u : ℕ) (neg predSide : Bool) (other : ℕ) : Bool :=
  let a := reconstructedCount predSide other
  let d := reconstructedSide predSide other
  let n := reconstructedN t u neg predSide other
  decide ((u ∣ d ∧ IsPrimePow d ∧ 4 ≤ a ∧ n%2=1 ∧ (2:ℤ)*a-1 < n ∧ n ≤ 81*a) →
    fastSquareCount n ≠ a)

private def candidateBound (t u : ℕ) (neg predSide : Bool) : ℕ :=
  ((t:ℤ)*((t:ℤ)+(if predSide then -1 else 1)*2*testSign neg*(u:ℤ))).toNat

private def checkDivisorPairs (t u : ℕ) (neg predSide : Bool) : Bool :=
  let bound := candidateBound t u neg predSide
  (List.range bound.sqrt).all fun j =>
    let d := j+1
    !decide (d ∣ bound) ||
      (modulusCandidatePassed t u neg predSide d &&
        modulusCandidatePassed t u neg predSide (bound/d))

def CheckCountParameter (t : ℕ) : Bool :=
  [1,2].all fun u => [false,true].all fun neg =>
    [false,true].all fun predSide => checkDivisorPairs t u neg predSide

private theorem recovered_divisor_checked {t u other : ℕ} {neg predSide : Bool}
    (h : checkDivisorPairs t u neg predSide = true)
    (hpos : 0 < candidateBound t u neg predSide) (hb : 0 < other)
    (hd : other ∣ candidateBound t u neg predSide) :
    modulusCandidatePassed t u neg predSide other = true := by
  obtain ⟨v,hv⟩ := hd
  have hv' : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    simp [hz] at hv
    omega
  obtain hh|hh := Nat.le_sqrt_of_eq_mul hv
  · have hm : other-1 ∈ List.range (candidateBound t u neg predSide).sqrt :=
      List.mem_range.mpr (by omega)
    have hf := List.all_eq_true.mp h _ hm
    have he : other-1+1 = other := by omega
    simp only [he] at hf
    have hdiv : other ∣ candidateBound t u neg predSide := ⟨v,hv⟩
    simp [hdiv] at hf
    exact hf.1
  · have hm : v-1 ∈ List.range (candidateBound t u neg predSide).sqrt :=
      List.mem_range.mpr (by omega)
    have hf := List.all_eq_true.mp h _ hm
    have he : v-1+1 = v := by omega
    simp only [he] at hf
    have hdiv : v ∣ candidateBound t u neg predSide := ⟨other,by rw [hv,mul_comm]⟩
    have hd' : candidateBound t u neg predSide/v = other := by
      rw [hv]
      exact Nat.mul_div_cancel _ hv'
    simp [hdiv,hd'] at hf
    exact hf.2

theorem count_alignment_check_excludes {n A : ℕ} (ho : Odd n) (ha : A = residueCount n)
    (h4 : 4 ≤ A) (hn : (2:ℤ)*A-1 < n) (hn81 : n ≤ 81*A)
    (x : CountAlignment n A) (hx : CheckCountParameter x.t = true) : False := by
  let neg := x.sign = -1
  let bn := decide neg
  let side := if x.predSide then A-1 else A
  let other := if x.predSide then A else A-1
  have hsign : testSign bn = x.sign := by
    rcases x.signCases with hs|hs <;> simp [bn,neg,hs,testSign]
  have hu : x.u ∈ ([1,2]:List ℕ) := by
    rcases x.uCases with he|⟨he,_⟩ <;> simp [he]
  have h1 := List.all_eq_true.mp hx x.u hu
  have h2 := List.all_eq_true.mp h1 bn (by cases bn <;> simp)
  have hc := List.all_eq_true.mp h2 x.predSide (by cases x.predSide <;> simp)
  have hOthers : (other:ℤ) = if x.predSide then (A:ℤ) else (A:ℤ)-1 := by
    cases hb : x.predSide <;> simp [other,hb,Nat.cast_sub (show 1 ≤ A by omega)]
  have hpPos := x.polynomial_pos
  have hpt : 0 < candidateBound x.t x.u bn x.predSide := by
    unfold candidateBound
    rw [hsign]
    omega
  have hpd : other ∣ candidateBound x.t x.u bn x.predSide := by
    apply Int.natCast_dvd_natCast.mp
    unfold candidateBound
    rw [hsign,Int.toNat_of_nonneg hpPos.le,hOthers]
    exact x.other_dvd
  have hOther : 0 < other := by dsimp [other]; split <;> omega
  have hpass := recovered_divisor_checked hc hpt hOther hpd
  have hAeq : reconstructedCount x.predSide other = A := by
    cases hb : x.predSide with
    | false => simp [reconstructedCount,other,hb]; omega
    | true => simp [reconstructedCount,other,hb]
  have hside : reconstructedSide x.predSide other = side := by
    cases hb : x.predSide with
    | false => simp [reconstructedSide,other,side,hb]; omega
    | true => simp [reconstructedSide,other,side,hb]
  have hdiv : side/x.u = x.d := by
    change (if x.predSide then A-1 else A)/x.u = _
    rw [x.side_eq]
    exact Nat.mul_div_cancel _ x.upos
  have hneq : reconstructedN x.t x.u bn x.predSide other = n := by
    unfold reconstructedN
    rw [hside,hdiv,hsign]
    push_cast
    rw [←x.n_eq]
    simp
  unfold modulusCandidatePassed at hpass
  rw [hAeq,hside,hneq] at hpass
  have hres := of_decide_eq_true hpass
  have hn0 : n ≠ 0 := by omega
  have he := x.side_eq
  change side = _ at he
  have hp : IsPrimePow side := x.sidePrime
  exact hres ⟨he ▸ dvd_mul_left _ _,hp,h4,by obtain ⟨a,haa⟩ := ho; omega,hn,hn81⟩
    ((fastSquareCount_eq hn0 ho).trans ha.symm)

def CheckCountShard (start width : ℕ) : Bool :=
  (List.range width).all fun j => CheckCountParameter (start+j)

theorem checked_count_shard {start width t : ℕ}
    (h : CheckCountShard start width = true) (h1 : start ≤ t) (h2 : t < start+width) :
    CheckCountParameter t = true := by
  have hm : t-start ∈ List.range width := List.mem_range.mpr (by omega)
  have he : start+(t-start) = t := by omega
  simpa [he] using List.all_eq_true.mp h _ hm

#print axioms fastSquareCount_eq
#print axioms count_alignment_check_excludes

end Ordowski224
