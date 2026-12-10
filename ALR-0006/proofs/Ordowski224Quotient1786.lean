import Ordowski224PellModular
import Ordowski224FiveWithThree

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

namespace Ordowski224

open PellCertificate

private def unit1786X : ℤ := 78064935471648262925
private def unit1786Y : ℤ := 1847205775499723178

private theorem unit1786_norm : unit1786X^2-1786*unit1786Y^2 = 1 := by decide +kernel

private def bands1786 : List Band := [
  ⟨42, 1, 1, 0, 3, 43⟩,
  ⟨127, 3, 42, 1, 4, 43⟩,
  ⟨169, 4, 127, 3, 19, 43⟩,
  ⟨803, 19, 169, 4, 23, 43⟩,
  ⟨972, 23, 803, 19, 180, 44⟩,
  ⟨7607, 180, 972, 23, 203, 43⟩,
  ⟨8579, 203, 7607, 180, 383, 43⟩,
  ⟨16186, 383, 8579, 203, 586, 43⟩,
  ⟨24765, 586, 16186, 383, 1555, 44⟩,
  ⟨65716, 1555, 24765, 586, 20801, 44⟩,
  ⟨879073, 20801, 65716, 1555, 22356, 43⟩,
  ⟨944789, 22356, 879073, 20801, 65513, 43⟩,
  ⟨2768651, 65513, 944789, 22356, 153382, 43⟩,
  ⟨6482091, 153382, 2768651, 65513, 679041, 43⟩,
  ⟨28697015, 679041, 6482091, 153382, 832423, 43⟩,
  ⟨35179106, 832423, 28697015, 679041, 1511464, 43⟩,
  ⟨63876121, 1511464, 35179106, 832423, 8389743, 44⟩,
  ⟨354559711, 8389743, 63876121, 1511464, 93798637, 44⟩,
  ⟨3964032942, 93798637, 354559711, 8389743, 102188380, 43⟩,
  ⟨4318592653, 102188380, 3964032942, 93798637, 911305677, 44⟩,
  ⟨38512774166, 911305677, 4318592653, 102188380, 1924799734, 44⟩,
  ⟨81344140985, 1924799734, 38512774166, 911305677, 16309703549, 43⟩,
  ⟨689265902046, 16309703549, 81344140985, 1924799734, 18234503283, 44⟩,
  ⟨770610043031, 18234503283, 689265902046, 16309703549, 216889239662, 44⟩,
  ⟨9165976375387, 216889239662, 770610043031, 18234503283, 1102680701593, 43⟩,
  ⟨46600491919966, 1102680701593, 9165976375387, 216889239662, 1319569941255, 43⟩,
  ⟨55766468295353, 1319569941255, 46600491919966, 1102680701593, 2422250642848, 43⟩,
  ⟨102366960215319, 2422250642848, 55766468295353, 1319569941255, 11008572512647, 43⟩,
  ⟨465234309156629, 11008572512647, 102366960215319, 2422250642848, 24439395668142, 43⟩,
  ⟨1032835578528577, 24439395668142, 465234309156629, 11008572512647, 59887363848931, 43⟩,
  ⟨2530905466213783, 59887363848931, 1032835578528577, 24439395668142, 84326759517073, 44⟩,
  ⟨3563741044742360, 84326759517073, 2530905466213783, 59887363848931, 1156135237570880, 44⟩,
  ⟨48859539047864463, 1156135237570880, 3563741044742360, 84326759517073, 2396597234658833, 43⟩,
  ⟨101282819140471286, 2396597234658833, 48859539047864463, 1156135237570880, 3552732472229713, 43⟩,
  ⟨150142358188335749, 3552732472229713, 101282819140471286, 2396597234658833, 5949329706888546, 43⟩,
  ⟨251425177328807035, 5949329706888546, 150142358188335749, 3552732472229713, 9502062179118259, 44⟩,
  ⟨401567535517142784, 9502062179118259, 251425177328807035, 5949329706888546, 72463764960716359, 43⟩,
  ⟨3062397925948806523, 72463764960716359, 401567535517142784, 9502062179118259, 81965827139834618, 43⟩,
  ⟨3463965461465949307, 81965827139834618, 3062397925948806523, 72463764960716359, 400327073520054831, 43⟩,
  ⟨16918259771812603751, 400327073520054831, 3463965461465949307, 81965827139834618, 482292900659889449, 43⟩,
  ⟨20382225233278553058, 482292900659889449, 16918259771812603751, 400327073520054831, 1847205775499723178, 44⟩,
  ⟨78064935471648262925, 1847205775499723178, 20382225233278553058, 482292900659889449, 78064935471648262925, 43⟩]

private def seeds1786 : List Point := [
  (2, 1),
  (378, 9),
  (7142, 169),
  (3382665762, 80042079),
  (63715210662, 1507656471),
  (1091668014318, 25831513839),
  (20562438738882, 486557189439),
  (9738903671551898102, 230446089533497049),
  (183440027099506977522, 4340636105939005041),
  (3142979644099209070058, 74370523920648816569)]

private theorem complete_seeds1786 :
    CheckBandSeeds 1786 unit1786X unit1786Y bands1786 seeds1786 = true := by decide +kernel

private def obstruction1786 (seed : Point) : Guard :=
  if seed.1 % 9 = 0 then ⟨4, true, 3, true⟩ else ⟨9, false, 0, true⟩

private theorem checked_orbits1786 :
    seeds1786.all (fun seed =>
      CheckCycle 1786 unit1786X unit1786Y seed 1 (obstruction1786 seed) ⟨6, []⟩) = true := by
  decide +kernel

/-- No positive solution of the quotient-1786 Pell equation has both residues. -/
theorem quotient1786_norm_excluded {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hx9 : x % 9 = 0) (hy4 : y % 4 = 3) : Norm 1786 (x,y) ≠ 4-1786 := by
  intro hn
  obtain ⟨seed, hseed, j, _, hpoint⟩ :=
    orbit_complete (by norm_num : (4:ℤ)<1786) (by decide : 1<unit1786X)
      (by decide : 0<unit1786Y) unit1786_norm (x,y) hx hy hn
  have hmem := checked_band_seed_coverage (by norm_num : (4:ℤ)<1786)
    (by decide : 1<unit1786X) (by decide : 0<unit1786Y) unit1786_norm complete_seeds1786 hseed
  have hcheck := List.all_eq_true.mp checked_orbits1786 seed hmem
  have hguard : (obstruction1786 seed).test (x,y) = true := by
    unfold obstruction1786
    split <;> simp [Guard.test,hx9,hy4]
  rw [←hpoint] at hguard
  exact List.not_mem_nil (checked_cycle_allowed hcheck j hguard)

/-- The exact equation with quotient 1786 forces the count to be odd when 9 divides n. -/
theorem quotient1786_even_count_excluded {n A : ℤ} (hn : 0 < n) (hA : 0 < A)
    (h9 : 9 ∣ n) (h2 : 2 ∣ A) : n^2-1 ≠ 1786*A*(A-1) := by
  intro heq
  have hx9 : (2*n)%9 = 0 := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h9 2)
  have hy4 : (2*A-1)%4 = 3 := by obtain ⟨a,ha⟩ := h2; omega
  exact quotient1786_norm_excluded (by omega) (by omega) hx9 hy4 (norm_ordowski_iff.mpr heq)

/-- If the exponent of 3 is five, the square count is even. Hence quotient
1786 is impossible, with no limit on the other prime factors. -/
theorem quotient1786_three_anchor_excluded {n m : ℕ} (hn : n = 3^5*m)
    (hm : 0 < m) (hcop : (3^5).Coprime m) :
    n^2-1 ≠ 1786*residueCount n*(residueCount n-1) := by
  intro heq
  have hn0 : 0 < n := by rw [hn]; positivity
  have hA0 := residueCount_pos n
  have h9 : 9 ∣ n := by rw [hn]; exact (by decide : 9 ∣ 3^5).trans (dvd_mul_right _ _)
  have h2 : 2 ∣ residueCount n := by
    have : NeZero m := ⟨hm.ne'⟩
    rw [hn, residueCount_mul hcop]
    exact (by decide +kernel : 2 ∣ residueCount (3^5)).trans (dvd_mul_right _ _)
  have hn1 : 1 ≤ n^2 := pow_pos hn0 _
  have hZ := congrArg (fun x : ℕ => (x:ℤ)) heq
  push_cast [Nat.cast_sub hn1,Nat.cast_sub hA0] at hZ
  exact quotient1786_even_count_excluded (by exact_mod_cast hn0) (by exact_mod_cast hA0)
    (by exact_mod_cast h9) (by exact_mod_cast h2) hZ

/-- Complete exclusion in the five-prime branch with least prime 3 and
second prime at least 18,908, for arbitrary positive exponents. -/
theorem five_with_three_exclusion_18908 {n a p q r s b c d e : ℕ}
    (hform : n = 3^a*p^b*q^c*r^d*s^e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : 18908 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ¬ (residueCount n*(residueCount n-1) ∣ n^2-1) := by
  rintro ⟨k,hquot⟩
  rw [mul_comm] at hquot
  rw [←mul_assoc] at hquot
  obtain ⟨rfl,rfl⟩ := five_with_three_reduction hform hp hq hr hs hP hpq hqr hrs ha hb hc hd he hquot
  let m := p^b*q^c*r^d*s^e
  have hm : 0 < m :=
    mul_pos (mul_pos (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (pow_pos hr.pos _)) (pow_pos hs.pos _)
  have hp3 := Nat.coprime_primes Nat.prime_three hp |>.mpr (by omega)
  have hq3 := Nat.coprime_primes Nat.prime_three hq |>.mpr (by omega)
  have hr3 := Nat.coprime_primes Nat.prime_three hr |>.mpr (by omega)
  have hs3 := Nat.coprime_primes Nat.prime_three hs |>.mpr (by omega)
  have hcop : (3^5).Coprime m :=
    ((((hp3.pow_right b).mul_right (hq3.pow_right c)).mul_right (hr3.pow_right d)).mul_right
       (hs3.pow_right e)).pow_left 5
  exact quotient1786_three_anchor_excluded (by simpa [m,mul_assoc] using hform) hm hcop hquot

#print axioms quotient1786_norm_excluded
#print axioms quotient1786_even_count_excluded
#print axioms quotient1786_three_anchor_excluded
#print axioms five_with_three_exclusion_18908

end Ordowski224
