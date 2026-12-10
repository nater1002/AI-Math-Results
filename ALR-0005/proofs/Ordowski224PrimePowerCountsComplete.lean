import Ordowski224CountCertificate

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

namespace Ordowski224

private theorem c1 : CheckCountShard 1 32 = true := by decide +kernel
private theorem c2 : CheckCountShard 33 32 = true := by decide +kernel
private theorem c3 : CheckCountShard 65 32 = true := by decide +kernel
private theorem c4 : CheckCountShard 97 32 = true := by decide +kernel
private theorem c5 : CheckCountShard 129 32 = true := by decide +kernel
private theorem c6 : CheckCountShard 161 32 = true := by decide +kernel
private theorem c7 : CheckCountShard 193 26 = true := by decide +kernel

theorem checked_count_parameter {t : ℕ} (h1 : 0 < t) (h2 : t ≤ 218) :
    CheckCountParameter t = true := by
  by_cases h : t < 33
  · exact checked_count_shard c1 (by omega) (by omega)
  by_cases h' : t < 65
  · exact checked_count_shard c2 (by omega) (by omega)
  by_cases h'' : t < 97
  · exact checked_count_shard c3 (by omega) (by omega)
  by_cases h4 : t < 129
  · exact checked_count_shard c4 (by omega) (by omega)
  by_cases h5 : t < 161
  · exact checked_count_shard c5 (by omega) (by omega)
  by_cases h6 : t < 193
  · exact checked_count_shard c6 (by omega) (by omega)
  exact checked_count_shard c7 (by omega) (by omega)

/-- An odd composite modulus with a prime-power count or predecessor count
cannot satisfy Ordowski's divisibility, regardless of its number of prime factors. -/
theorem prime_power_counts_excluded {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime)
    (hp : IsPrimePow (residueCount n) ∨ IsPrimePow (residueCount n-1)) :
    ¬ (residueCount n*(residueCount n-1) ∣ n^2-1) := by
  by_cases h : 5 ≤ n.primeFactors.card
  · exact many_primes_no_prime_power_counts (by omega) ho h hp
  intro hsol
  obtain ⟨h4,hBig⟩ := odd_composite_count_lower hn ho hc
  have h81 := up_to_four_count_ratio (by omega) ho (by omega : n.primeFactors.card ≤ 4)
  obtain ⟨x⟩ := exists_count_alignment ho h4 hBig hp hsol
  have hparam := checked_count_parameter x.tpos (parameter_bound_218 h4 h81 x)
  exact count_alignment_check_excludes ho rfl h4 hBig h81 x hparam

#print axioms checked_count_parameter
#print axioms prime_power_counts_excluded

end Ordowski224
