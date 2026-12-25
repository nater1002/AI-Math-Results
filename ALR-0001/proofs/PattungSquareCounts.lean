/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Adapted to Lean 4.36 and the original verified AI-Math-Lab count.
   Source: https://github.com/shaivsaga/oeis-a224-partial-lean/blob/484b17d3f03eda6ae3de139405c69441e69268ae/SquareCounts.lean
   Changes: narrowed imports; existing verified count and CRT proof reused. -/
import OrdowskiExternalBase

/-!
# Counting squares modulo an odd number

The definition of `a` is that of Formal Conjectures, OEIS/224. The prime-power
recurrence counts unit and nonunit squares separately. The Chinese remainder theorem
then lets us remove one complete prime power at a time.
-/

namespace OeisA224

/- The finite-set count is supplied by OrdowskiExternalBase, with a defeq certificate. -/

/-- The congruence forces oddness and gives an integral quotient. -/
lemma square_modEq_one_iff_odd_and_dvd (n : ℕ) (hn : 1 < n) :
    (n ^ 2 ≡ 1 [MOD a n * (a n - 1)]) ↔
      Odd n ∧ a n * (a n - 1) ∣ (n - 1) * (n + 1) := by
  have hsq : n ^ 2 = (n - 1) * (n + 1) + 1 := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  have hd : (1 ≡ n ^ 2 [MOD a n * (a n - 1)]) ↔
      a n * (a n - 1) ∣ (n - 1) * (n + 1) := by
    have hpos : 1 ≤ n ^ 2 := pow_pos (by omega : 0 < n) 2
    rw [Nat.modEq_iff_dvd' hpos, hsq, Nat.add_sub_cancel]
  constructor
  · intro h
    have hm := hd.mp h.symm
    refine ⟨⟨n / 2, ?_⟩, hm⟩
    have he : 2 ∣ a n * (a n - 1) := by
      by_cases ha : 2 ∣ a n
      · exact dvd_mul_of_dvd_left ha _
      · exact dvd_mul_of_dvd_right (show 2 ∣ a n - 1 by omega) _
    rcases Nat.prime_two.dvd_mul.mp (dvd_trans he hm) with h₁ | h₂ <;> omega
  · rintro ⟨_, h⟩
    exact (hd.mpr h).symm

/-- Express the congruence as an equality in the natural numbers. -/
lemma quotient_exists (n : ℕ) (hn : 1 < n)
    (h : n ^ 2 ≡ 1 [MOD a n * (a n - 1)]) :
    ∃ k : ℕ, n ^ 2 = k * (a n * (a n - 1)) + 1 := by
  have hs : 1 ≤ n ^ 2 := pow_pos (show 0 < n by omega) 2
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hs).mp h.symm
  refine ⟨k, ?_⟩
  calc
    n ^ 2 = n ^ 2 - 1 + 1 := (Nat.sub_add_cancel hs).symm
    _ = k * (a n * (a n - 1)) + 1 := by rw [hk, Nat.mul_comm k]

/-- Closed formula: reuse the independently checked project theorem. -/
lemma odd_prime_power_count (p e : ℕ) (hp : p.Prime) (ho : Odd p)
    (_he : 1 ≤ e) :
    2 * (p + 1) * a (p ^ e) =
      p ^ (e + 1) + (if e % 2 = 0 then p + 2 else 2 * p + 1) := by
  rw [a_eq_residueCount, Ordowski224.residueCount_odd_prime_power hp ho]
  simp only [Nat.even_iff]

/-- The exponent-one case has quotient four. -/
lemma odd_prime_product_dvd (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    a p * (a p - 1) ∣ (p - 1) * (p + 1) := by
  have hct := odd_prime_power_count p 1 hp ho le_rfl
  norm_num at hct
  have hid : 2 * a p = p + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p + 1 by omega)
    nlinarith only [hct]
  have haa : 2 * (a p - 1) = p - 1 := by omega
  refine ⟨4, ?_⟩
  calc
    (p - 1) * (p + 1) = 2 * (a p - 1) * (2 * a p) := by rw [haa, hid]
    _ = _ := by ring

/-- CRT multiplicativity via the already verified project lemma. -/
lemma a_mul_of_coprime (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hc : Nat.Coprime u v) : a (u * v) = a u * a v :=
  OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime hu hv hc

/-! ## The integral quotient cannot be a square -/

lemma a_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  rw [a, ite_eq_right hn.ne']
  exact Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr hn, by simp⟩⟩

/-- If `a n` were smaller than the square root, the first `a n + 1` squares
would already give more than `a n` distinct residues. -/
lemma le_a_sq (n : ℕ) (hn : 1 < n) : n ≤ a n ^ 2 := by
  by_contra! h
  let f := fun x : ℕ => x ^ 2 % n
  have hcard : ((Finset.range n).image f).card = a n := by
    rw [a, ite_eq_right (by omega : n ≠ 0)]
  have hsmall : a n + 1 ≤ n :=
    (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (a n)).trans_lt h
  have hf (x : ℕ) (hx : x ∈ Finset.range (a n + 1)) : f x = x ^ 2 := by
    have hx' : x ≤ a n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    exact Nat.mod_eq_of_lt ((Nat.pow_le_pow_left hx' 2).trans_lt h)
  have hinj : Set.InjOn f ↑(Finset.range (a n + 1)) := by
    intro x hx y hy hxy
    rw [hf x hx, hf y hy] at hxy
    exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hxy
  have hle := Finset.card_le_card
    (Finset.image_subset_image (f := f) (Finset.range_mono hsmall))
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcard] at hle
  omega

lemma odd_of_dvd {d n : ℕ} (ho : Odd n) (hd : d ∣ n) : Odd d :=
  Nat.not_even_iff_odd.mp fun he => ho.not_two_dvd_nat (he.two_dvd.trans hd)

/-- A proper factorization produces a collision even after quotienting by
reflection. For `n = u * v`, take the half-difference and half-sum. -/
private lemma half_collision (n : ℕ) (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) :
    ∃ x y : ℕ, x < y ∧ y ≤ n / 2 ∧ y ^ 2 = x ^ 2 + n := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hc
  have ha1 : 1 < a := by
    by_contra! h
    have hh := Nat.mul_le_mul_right b h
    rw [hab, one_mul] at hh
    exact (not_le.mpr hb) hh
  have hb1 : 1 < b := by
    by_contra! h
    have hh := Nat.mul_le_mul_left a h
    rw [hab, mul_one] at hh
    exact (not_le.mpr ha) hh
  have ha2 := Nat.odd_iff.mp (odd_of_dvd ho (show a ∣ n from ⟨b, hab.symm⟩))
  have hb2 := Nat.odd_iff.mp (odd_of_dvd ho
    (show b ∣ n from ⟨a, hab.symm.trans (Nat.mul_comm a b)⟩))
  obtain ⟨u, v, hu, huv, hv, hu2, hv2, hprod⟩ :
      ∃ u v : ℕ, 3 ≤ u ∧ u ≤ v ∧ 3 ≤ v ∧ u % 2 = 1 ∧ v % 2 = 1 ∧ u * v = n := by
    rcases le_total a b with h | h
    · exact ⟨a, b, by omega, h, by omega, ha2, hb2, hab⟩
    · exact ⟨b, a, by omega, h, by omega, hb2, ha2, (Nat.mul_comm b a).trans hab⟩
  have hadd : u + v ≤ n := by
    nlinarith only [Nat.mul_le_mul_left u hv, Nat.mul_le_mul_right v hu, hprod,
      Nat.zero_le u, Nat.zero_le v]
  let x := (v - u) / 2
  let y := (u + v) / 2
  have hvx : v = 2 * x + u := by dsimp [x]; omega
  have hyx : y = x + u := by dsimp [x, y]; omega
  refine ⟨x, y, by omega, by dsimp [y]; omega, ?_⟩
  rw [hyx, ← hprod, hvx]
  ring

/-- At an odd composite modulus the half-interval of representatives
contains a repeated square. -/
lemma two_mul_a_le (n : ℕ) (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) :
    2 * a n ≤ n := by
  let f := fun x : ℕ => x ^ 2 % n
  let H := Finset.range (n / 2 + 1)
  have hsym (x : ℕ) (hx : x < n) : f (n - x) = f x := by
    have hid : (n - x) ^ 2 + 2 * x * n = x ^ 2 + n * n := by
      generalize ht : n - x = t
      have hnt : n = t + x := by omega
      rw [hnt]
      ring
    have hrem (u v : ℕ) : (u + v * n) % n = u % n := by
      rw [Nat.add_mod]
      simp
    change (n - x) ^ 2 % n = x ^ 2 % n
    rw [← hrem ((n - x) ^ 2) (2 * x), hid, hrem]
  have hsub : (Finset.range n).image f ⊆ H.image f := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hx' := Finset.mem_range.mp hx
    by_cases h : x ≤ n / 2
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), rfl⟩
    · exact Finset.mem_image.mpr ⟨n - x, Finset.mem_range.mpr (by omega), hsym _ hx'⟩
  have hstrict : (H.image f).card < H.card := by
    refine lt_of_le_of_ne Finset.card_image_le ?_
    intro he
    obtain ⟨x, y, hxy, hy, hs⟩ := half_collision n hn ho hc
    have hxH : x ∈ H := Finset.mem_range.mpr (by omega)
    have hyH : y ∈ H := Finset.mem_range.mpr (by omega)
    have hEq : f x = f y := by simp [f, hs]
    exact hxy.ne ((Finset.card_image_iff.mp he) hxH hyH hEq)
  have hlt := (Finset.card_le_card hsub).trans_lt hstrict
  have hcard : H.card = n / 2 + 1 := Finset.card_range _
  have ha : ((Finset.range n).image f).card = a n := by
    rw [a, ite_eq_right (by omega : n ≠ 0)]
  rw [hcard, ha] at hlt
  omega

/-- Write the count as `t + 1`. The bounds give `4 < k < 2n`. If `k = m²`,
the squares of `m(2t+1)` and `2n` would differ by just `k - 4`. -/
private lemma quotient_gap (n t k : ℕ) (hn : 1 < n) (hl : n ≤ (t + 1) ^ 2)
    (hu : 2 * (t + 1) ≤ n) (hk : n ^ 2 = k * ((t + 1) * t) + 1) :
    ∀ m : ℕ, k ≠ m ^ 2 := by
  have ht : 1 ≤ t := by
    by_contra! h
    have ht0 : t = 0 := by omega
    rw [ht0] at hl
    norm_num at hl
    omega
  have hk₁ : 4 < k := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right ((t + 1) * t) h
    nlinarith only [hmul, Nat.mul_le_mul hu hu, hk, ht]
  have hden : n ≤ 2 * ((t + 1) * t) := by
    nlinarith only [hl, Nat.mul_le_mul_left (t + 1) ht]
  have hk₂ : k < 2 * n := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right ((t + 1) * t) h
    nlinarith only [hmul, Nat.mul_le_mul_left n hden, hk]
  intro m hm
  subst k
  have hsq : (m * (2 * t + 1)) ^ 2 + 4 = (2 * n) ^ 2 + m ^ 2 := by
    nlinarith only [hk]
  have hlt : 2 * n < m * (2 * t + 1) := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul h h, hk₁, hsq]
  have hle : 2 * n + 1 ≤ m * (2 * t + 1) := hlt
  nlinarith only [Nat.mul_le_mul hle hle, hk₂, hsq, hn]

lemma quotient_not_square (n k : ℕ) (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime)
    (hk : n ^ 2 = k * (a n * (a n - 1)) + 1) :
    ∀ m : ℕ, k ≠ m ^ 2 := by
  have ha := a_pos n (by omega)
  have he : a n - 1 + 1 = a n := Nat.sub_add_cancel ha
  apply quotient_gap n (a n - 1) k hn
  · rw [he]
    exact le_a_sq n hn
  · rw [he]
    exact two_mul_a_le n hn ho hc
  · rw [he]
    exact hk

end OeisA224
