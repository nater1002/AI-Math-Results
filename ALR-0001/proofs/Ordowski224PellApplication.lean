import Ordowski224PellBands
import Ordowski224PrimePower

set_option autoImplicit false

namespace Ordowski224.PellCertificate

private theorem twice_dvd_iff {m n : ℕ} : 2*(m:ℤ) ∣ 2*(n:ℤ) ↔ m ∣ n := by
  rw [mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0), Int.natCast_dvd_natCast]

/-- The terminal certificate consumes only divisibility necessities of
the second-prime first-power placement. -/
theorem second_simple_witness {p q r s a c d n cap : ℕ}
    (hform : n = p^a*q*r^c*s^d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 2 ≤ a) (hc : 2 ≤ c) :
    PrefixBase ⟨p,q,cap⟩ (2*(n:ℤ)) ∧ ThirdSquare ⟨p,q,cap⟩ (2*(n:ℤ)) r := by
  have hpd : p^2 ∣ n := by
    rw [hform]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p ha) _) _) _
  have hqd : q ∣ n := by
    rw [hform]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl q) _) _) _
  have hrd : r^2 ∣ n := by
    rw [hform]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow r hc) _) _
  have hcopq : q.Coprime (p^a*r^c*s^d) :=
    (((Nat.coprime_primes hq hp).mpr (by omega)).pow_right a |>.mul_right
      (((Nat.coprime_primes hq hr).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes hq hs).mpr (by omega)).pow_right d)
  have hq2 : ¬q^2 ∣ n := by
    intro hq2
    have he : n = q*(p^a*r^c*s^d) := by rw [hform]; ring
    have h : q ∣ p^a*r^c*s^d := by
      rw [he, pow_two] at hq2
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2
    exact ((hq.coprime_iff_not_dvd).mp hcopq) h
  refine ⟨?_, ?_⟩
  · unfold PrefixBase
    push_cast
    refine ⟨?_, twice_dvd_iff.mpr hqd, ?_⟩
    · exact_mod_cast (twice_dvd_iff.mpr hpd)
    · exact fun h => hq2 (twice_dvd_iff.mp (by exact_mod_cast h))
  · unfold ThirdSquare
    refine ⟨hqr, Nat.odd_iff.mp (hr.odd_of_ne_two (by have := hp.two_le; omega)), ?_, ?_⟩
    · exact ((Nat.coprime_primes hr hp).mpr (by omega)).mul_right
        ((Nat.coprime_primes hr hq).mpr (by omega))
    · exact_mod_cast (twice_dvd_iff.mpr hrd)

theorem second_simple_point {k p q r s a c d n cap : ℕ} {hi : ℤ}
    (hform : n = p^a*q*r^c*s^d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 2 ≤ a) (hc : 2 ≤ c)
    (hquotient : n^2-1 = k*residueCount n*(residueCount n-1))
    (hheight : (2*(residueCount n:ℤ)-1) < hi) :
    let z : Point := (2*(n:ℤ),2*(residueCount n:ℤ)-1)
    (0 < z.1 ∧ 0 < z.2 ∧ Norm k z = 4-(k:ℤ) ∧ 1 ≤ z.2 ∧ z.2 < hi) ∧
      PrefixBase ⟨p,q,cap⟩ z.1 ∧ ThirdSquare ⟨p,q,cap⟩ z.1 r := by
  have hn : 0 < n := by
    rw [hform]
    exact mul_pos (mul_pos (mul_pos (pow_pos hp.pos _) hq.pos) (pow_pos hr.pos _)) (pow_pos hs.pos _)
  have hna : 1 ≤ n^2 := by nlinarith
  have hA : 1 ≤ residueCount n := residueCount_pos n
  have h := congrArg (fun x : ℕ => (x:ℤ)) hquotient
  push_cast [Nat.cast_sub hA, Nat.cast_sub hna] at h
  have hpos : (0:ℤ) < n := by exact_mod_cast hn
  have hcount : (1:ℤ) ≤ residueCount n := by exact_mod_cast hA
  exact ⟨⟨by dsimp; omega, by dsimp; omega, norm_ordowski_iff.mpr h, by dsimp; omega, hheight⟩,
    second_simple_witness hform hp hq hr hs hpq hqr hrs ha hc⟩

#print axioms second_simple_witness
#print axioms second_simple_point

end Ordowski224.PellCertificate
