import Ordowski224ScaleError
import Ordowski224CountDensity

set_option autoImplicit false

namespace Ordowski224.Scales

/-- One scale per simple prime, two per repeated prime. -/
def scaleCount (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, if n.factorization p = 1 then 1 else 2

theorem scaleCount_le (n : ℕ) : scaleCount n ≤ 2*n.primeFactors.card := by
  apply le_trans (Finset.sum_le_card_nsmul _ _ 2 ?_)
  · simp [mul_comm]
  · intro p _
    split <;> omega

private def coeff (p e : ℕ) := if Even e then p+2 else 2*p+1

private theorem coeff_odd {p : ℕ} (ho : Odd p) (e : ℕ) : Odd (coeff p e) := by
  obtain ⟨j,hj⟩ := ho
  unfold coeff
  split
  · exact ⟨j+1,by omega⟩
  · exact ⟨p,rfl⟩

private theorem coeff_bounds {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    p ≤ coeff p e ∧ coeff p e ≤ p^2 ∧ coeff p e ≤ p*(p+1) ∧
      coeff p e ^ 2 ≤ 5 * (p*(p+1)) := by
  unfold coeff
  split <;> refine ⟨by omega,?_,?_,?_⟩ <;> nlinarith

private def first {p : ℕ} (hp : p.Prime) (ho : Odd p) : Atom :=
  ⟨p,1,1,p,p+1,by decide,hp.pos,le_rfl,by decide,ho,by decide,Or.inl ⟨rfl,rfl⟩⟩

private def interim {p : ℕ} (hp : p.Prime) (ho : Odd p) : Atom :=
  ⟨p,1,1,p+1,p,by decide,hp.pos,le_rfl,by decide,ho,by decide,Or.inr ⟨rfl,rfl⟩⟩

private def last {p e : ℕ} (hp : 3 ≤ p) (ho : Odd p) (he : 2 ≤ e) : Atom :=
  ⟨p^(e+1),coeff p e,p*(p+1),p^(e+1),p^(e+1)+coeff p e,
   (by have := (coeff_bounds hp e).1; omega),
   (coeff_bounds hp e).2.1.trans (Nat.pow_le_pow_right (by omega) (by omega)),
   (coeff_bounds hp e).2.2.1,(coeff_bounds hp e).2.2.2,ho.pow,
   coeff_odd ho e,Or.inl ⟨rfl,rfl⟩⟩

private theorem local_path {N p e : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : 1 ≤ e) (hN : p^e ≤ N) :
    ∃ b, Path N 1 one b (if e = 1 then 1 else 2) ∧
      b.u = p^e ∧ b.v = 2*residueCount (p^e) := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := ho
    omega
  have hpN : p ≤ N := by
    simpa using (Nat.pow_le_pow_right hp.pos he).trans hN
  let b : Point := ⟨p^e, 2*residueCount (p^e), pow_pos hp.pos _,
    mul_pos (by decide) (residueCount_pos _)⟩
  refine ⟨b,?_,rfl,rfl⟩
  by_cases h1 : e = 1
  · rw [ite_eq_left h1]
    have hs : (first hp ho).scale ≤ N := by
      simpa [first,Atom.scale] using hpN
    apply Path.cons (first hp ho) _ (Atom.sone _) hs (Path.nil _ b)
    simp only [Move,one,b,first,h1,pow_one,one_mul,mul_one]
    exact ⟨trivial,by exact_mod_cast two_count_prime hp ho⟩
  · rw [ite_eq_right h1]
    have h2 : 2 ≤ e := by omega
    let mid : Point := ⟨p+1,p,by omega,hp.pos⟩
    have hm : Move one mid (interim hp ho) := by simp [Move,one,mid,interim]
    have hf : Move mid b (last h3 ho h2) := by
      simp only [Move,b,mid,last]
      constructor
      · rw [pow_succ]; ring
      · have hc : 2*(p+1)*residueCount (p^e) = p^(e+1)+coeff p e :=
          residueCount_odd_prime_power hp ho e
        rw [←hc]
        ring
    have hs : (interim hp ho).scale = (p:ℚ) := by simp [interim,Atom.scale]
    have hmid : (interim hp ho).scale ≤ (last h3 ho h2).scale := by
      rw [hs,Atom.scale,le_div_iff₀ (Atom.dpos _)]
      have htop : p * coeff p e ≤ p^(e+1) := by
        rw [pow_succ,mul_comm]
        exact Nat.mul_le_mul_right p
          ((coeff_bounds h3 e).2.1.trans (Nat.pow_le_pow_right hp.pos h2))
      exact_mod_cast htop
    have hend : (last h3 ho h2).scale ≤ N := by
      rw [Atom.scale,div_le_iff₀ (Atom.dpos _)]
      have htop : p^(e+1) ≤ N * coeff p e := by
        rw [pow_succ]
        exact Nat.mul_le_mul hN (coeff_bounds h3 e).1
      exact_mod_cast htop
    exact .cons _ hm (Atom.sone _) (hmid.trans hend) (.cons _ hf hmid hend (.nil _ _))

/-- A sorted, integer-valued path from the raw residue-count definition,
    including interleaved prime and prime-power events. -/
theorem count_path {n : ℕ} (hn : n ≠ 0) (ho : Odd n) :
    ∃ b, Path n 1 one b (scaleCount n) ∧ b.u = n ∧
      b.v = 2^n.primeFactors.card * residueCount n := by
  have haux (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      ∃ b, Path n 1 one b (∑ p ∈ s, if n.factorization p = 1 then 1 else 2) ∧
        b.u = ∏ p ∈ s, p^n.factorization p ∧
        b.v = 2^s.card * ∏ p ∈ s, residueCount (p^n.factorization p) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨one,by simpa using Path.nil (N:=n) 1 one,by simp [one],by simp [one]⟩
    | @insert p s hnot ih =>
      have hpn : p ∈ n.primeFactors := hs (Finset.mem_insert_self _ _)
      have hP := Nat.prime_of_mem_primeFactors hpn
      have hd := Nat.dvd_of_mem_primeFactors hpn
      have hpow : p ^ n.factorization p ≤ n :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p)
      obtain ⟨b,hb,hu,hv⟩ := local_path hP (Odd.of_dvd_nat ho hd)
        (hP.factorization_pos_of_dvd hn hd) hpow
      obtain ⟨c,hc,hcu,hcv⟩ := ih (by intro q hq; exact hs (Finset.mem_insert_of_mem hq))
      refine ⟨b.prod c,?_,?_,?_⟩
      · rw [Finset.sum_insert hnot]
        exact hb.merge hc
      · simp only [Point.prod,hu,hcu,Finset.prod_insert hnot]
      · simp only [Point.prod,hv,hcv,Finset.card_insert_of_notMem hnot,
          Finset.prod_insert hnot,pow_succ]
        ring
  obtain ⟨b,hb,hu,hv⟩ := haux n.primeFactors (by exact fun _ h => h)
  rw [← Nat.prod_primeFactors_pow_factorization hn] at hu
  rw [← residueCount_factorization hn] at hv
  exact ⟨b,hb,hu,hv⟩

#print axioms count_path

end Ordowski224.Scales
