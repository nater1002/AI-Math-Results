import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Ordowski224

/-- The finite-set definition in Formal Conjectures OEIS/224, including its value at zero. -/
def residueCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else ((Finset.range n).image (fun k : ℕ => k^2 % n)).card

private def squares (R : Type) [Monoid R] [Fintype R] [DecidableEq R] : Finset R :=
  Finset.univ.image (fun r : R => r^2)

private theorem mem_squares {R : Type} [Monoid R] [Fintype R] [DecidableEq R] (z : R) :
    z ∈ squares R ↔ ∃ x : R, x^2 = z := by simp [squares]

theorem residueCount_zmod (n : ℕ) [NeZero n] : residueCount n = (squares (ZMod n)).card := by
  have heq : (squares (ZMod n)).image ZMod.val =
      (Finset.range n).image (fun k : ℕ => k^2 % n) := by
    ext z
    constructor
    · intro hz
      obtain ⟨_, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x,rfl⟩ := (mem_squares _).mp ha
      refine Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr x.val_lt, ?_⟩
      rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    · intro hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨(j : ZMod n)^2, (mem_squares _).mpr ⟨_,rfl⟩, ?_⟩
      rw [← Nat.cast_pow, ZMod.val_natCast]
  rw [residueCount, ite_eq_right (NeZero.ne n), ← heq, Finset.card_image_of_injective _ (ZMod.val_injective n)]

theorem residueCount_mul {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    residueCount (m*n) = residueCount m * residueCount n := by
  let i := ZMod.chineseRemainder hc
  have heq : (squares (ZMod (m*n))).image i = squares (ZMod m) ×ˢ squares (ZMod n) := by
    ext z
    constructor
    · intro hz
      obtain ⟨_,ha,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x,rfl⟩ := (mem_squares _).mp ha
      rw [map_pow, Finset.mem_product]
      exact ⟨(mem_squares _).mpr ⟨(i x).1,rfl⟩, (mem_squares _).mpr ⟨(i x).2,rfl⟩⟩
    · intro hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
      obtain ⟨x,hx⟩ := (mem_squares _).mp hx
      obtain ⟨y,hy⟩ := (mem_squares _).mp hy
      refine Finset.mem_image.mpr ⟨(i.symm (x,y))^2, (mem_squares _).mpr ⟨_,rfl⟩, ?_⟩
      rw [map_pow, i.apply_symm_apply]
      exact Prod.ext hx hy
  rw [residueCount_zmod, residueCount_zmod, residueCount_zmod,
    ← Finset.card_product, ← heq, Finset.card_image_of_injective _ i.injective]

theorem residueCount_odd_prime {s : ℕ} (hs : s.Prime) (hodd : Odd s) :
    residueCount s = s/2+1 := by
  let _ : Fact s.Prime := ⟨hs⟩
  have hs0 := hs.pos
  obtain ⟨j,hj⟩ := hodd
  let f := fun k : ℕ => (k : ZMod s)^2
  have heq : squares (ZMod s) = (Finset.range (s/2+1)).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,rfl⟩ := (mem_squares _).mp hz
      by_cases hu : u.val ≤ s/2
      · exact Finset.mem_image.mpr ⟨u.val, Finset.mem_range.mpr (by omega),
          by simp [f]⟩
      · have huv := u.val_lt
        refine Finset.mem_image.mpr ⟨s-u.val, Finset.mem_range.mpr (by omega), ?_⟩
        simp [f, Nat.cast_sub huv.le]
    · intro hz
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
      exact (mem_squares _).mpr ⟨_,rfl⟩
  rw [residueCount_zmod, heq, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with eq | eq
  · have h := (ZMod.natCast_eq_natCast_iff' a b s).mp eq
    rwa [Nat.mod_eq_of_lt (by omega : a < s), Nat.mod_eq_of_lt (by omega : b < s)] at h
  · have hsum : ((a+b : ℕ) : ZMod s) = (0 : ℕ) := by rw [Nat.cast_add, eq]; simp
    have h := (ZMod.natCast_eq_natCast_iff' (a+b) 0 s).mp hsum
    rw [Nat.mod_eq_of_lt (by omega : a+b < s), Nat.zero_mod] at h
    omega

#print axioms residueCount_zmod
#print axioms residueCount_mul
#print axioms residueCount_odd_prime

/-- An odd prime occurring to the first power yields a divisor of the fixed core norm. -/
theorem last_prime_half_dvd_core {m s : ℕ} (hm : 0 < m) (hs : s.Prime) (hs2 : s ≠ 2)
    (hc : m.Coprime s)
    (h : (m*s)^2 ≡ 1 [MOD residueCount (m*s) * (residueCount (m*s)-1)]) :
    s/2+1 ∣ m^2-1 := by
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero s := ⟨hs.ne_zero⟩
  have hodd := hs.odd_of_ne_two hs2
  let d := s/2+1
  have hsd : s+1 = 2*d := by obtain ⟨j,hj⟩ := hodd; dsimp [d]; omega
  have hcount : residueCount (m*s) = residueCount m * d := by
    rw [residueCount_mul hc, residueCount_odd_prime hs hodd]
  have hd : d ∣ residueCount (m*s) := by rw [hcount]; exact dvd_mul_left _ _
  have hsmall := Nat.ModEq.of_dvd (dvd_mul_of_dvd_left hd _) h
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hsmall
  have hneg : (s : ZMod d) = -1 := by
    have hsum : (s : ZMod d) + 1 = 0 := by
      calc
        _ = ((s+1 : ℕ) : ZMod d) := by simp
        _ = ((2*d : ℕ) : ZMod d) := by rw [hsd]
        _ = 0 := by simp
    exact eq_neg_of_add_eq_zero_left hsum
  have hnorm : ((m^2 : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
    calc
      _ = ((m : ZMod d) * (s : ZMod d))^2 := by rw [hneg]; simp
      _ = _ := by simpa only [Nat.cast_pow, Nat.cast_mul] using hcast
  exact (Nat.modEq_iff_dvd' (show 1 ≤ m^2 by exact Nat.one_le_pow 2 m hm)).mp
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp hnorm.symm)

/-- A direct last-prime height independent of the Pell quotient. -/
theorem last_prime_lt_twice_core_square {m s : ℕ} (hm : 1 < m) (hs : s.Prime)
    (hs2 : s ≠ 2) (hc : m.Coprime s)
    (h : (m*s)^2 ≡ 1 [MOD residueCount (m*s) * (residueCount (m*s)-1)]) :
    s < 2*m^2 := by
  have hpos : 0 < m^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hm (by decide))
  have hle := Nat.le_of_dvd hpos (last_prime_half_dvd_core (by omega) hs hs2 hc h)
  omega

#print axioms last_prime_half_dvd_core
#print axioms last_prime_lt_twice_core_square

private theorem core_count : residueCount 525 = 88 := by
  have h : (525 : ℕ) = (3*25)*7 := by decide
  rw [h, residueCount_mul (by decide : (3*25).Coprime 7),
    residueCount_mul (by decide : Nat.Coprime 3 25)]
  decide +kernel

set_option maxRecDepth 4096 in
/-- All divisors of the fixed core norm are exhausted by the factors 8, 131 and 263. -/
private theorem corner_divisor_test {d : ℕ} (hd : d ∣ 275624) :
    ¬ (525*(2*d-1))^2 ≡ 1 [MOD (88*d)*(88*d-1)] := by
  have hprod : d ∣ (2^3)*(131*263) := hd
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hprod
  obtain ⟨w, t, hw, ht, rfl⟩ := Nat.dvd_mul.mp hv
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hu
  rcases (Nat.dvd_prime (by decide : Nat.Prime 131)).mp hw with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide +kernel : Nat.Prime 263)).mp ht with rfl | rfl <;>
    have hie : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals rcases hie with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The original square-residue congruence fails for 3 * 5² * 7 * s at every prime s > 7. -/
theorem corner_no_congruence {s : ℕ} (hs : s.Prime) (hgt : 7 < s) :
    ¬ (525*s)^2 ≡ 1 [MOD residueCount (525*s) * (residueCount (525*s)-1)] := by
  let _ : NeZero s := ⟨hs.ne_zero⟩
  have hc : (525 : ℕ).Coprime s := by
    apply Nat.Coprime.symm
    apply hs.coprime_iff_not_dvd.mpr
    intro h
    rw [show (525 : ℕ) = 3*5*5*7 by decide, hs.dvd_mul, hs.dvd_mul, hs.dvd_mul] at h
    rcases h with ((h|h)|h)|h <;> have hle := Nat.le_of_dvd (by decide) h <;> omega
  have hodd := hs.odd_of_ne_two (by omega)
  let d := s/2+1
  have hsd : s+1 = 2*d := by obtain ⟨j,hj⟩ := hodd; dsimp [d]; omega
  intro h
  have hd := last_prime_half_dvd_core (by decide : 0 < 525) hs (by omega) hc h
  rw [residueCount_mul hc, core_count, residueCount_odd_prime hs hodd] at h
  apply corner_divisor_test hd
  change (525*(2*d-1))^2 ≡ 1 [MOD (88*d)*(88*d-1)]
  rwa [show 2*d-1 = s by omega]

#print axioms corner_no_congruence

end Ordowski224
