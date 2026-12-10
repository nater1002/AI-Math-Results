import Ordowski224Corner
import Ordowski224PellCertificate
import Mathlib.RingTheory.ZMod.UnitsCyclic

set_option autoImplicit false

namespace Ordowski224

/-- Squares of the complete residue system, using natural representatives. -/
private def representatives (n : ℕ) : Finset ℕ :=
  (Finset.range n).image fun x => x^2 % n

private theorem mem_representatives {n a : ℕ} (hn : 0 < n) :
    a ∈ representatives n ↔ ∃ x : ℕ, x^2 % n = a := by
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    exact Finset.mem_image.mpr ⟨x % n, Finset.mem_range.mpr (Nat.mod_lt _ hn),
      (Nat.pow_mod x 2 n).symm⟩

theorem residueCount_pos (n : ℕ) : 0 < residueCount n := by
  by_cases h : n = 0
  · simp [residueCount, h]
  · rw [show residueCount n = (representatives n).card by simp [residueCount, representatives, h]]
    exact Finset.card_pos.mpr ⟨0, (mem_representatives (Nat.pos_of_ne_zero h)).mpr ⟨0, by simp⟩⟩

theorem residueCount_dvd_iff_pell {n : ℕ} (hn : 0 < n) :
    residueCount n * (residueCount n-1) ∣ n^2-1 ↔
    ∃ k : ℕ, PellCertificate.Norm k (2*(n:ℤ),2*(residueCount n:ℤ)-1) = 4-(k:ℤ) := by
  have ha : 1 ≤ residueCount n := residueCount_pos n
  have hn2 : 1 ≤ n^2 := by nlinarith
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k, PellCertificate.norm_ordowski_iff.mpr ?_⟩
    have h := congrArg (fun x : ℕ => (x : ℤ)) hk
    push_cast [Nat.cast_sub ha, Nat.cast_sub hn2] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub ha, Nat.cast_sub hn2]
    simpa [mul_comm, mul_left_comm, mul_assoc] using PellCertificate.norm_ordowski_iff.mp hk

private def unitValues (n : ℕ) [NeZero n] : Finset ℕ :=
  Finset.univ.image fun u : (ZMod n)ˣ => ((u : ZMod n)^2).val

private theorem mem_unitValues {n a : ℕ} [NeZero n] :
    a ∈ unitValues n ↔ ∃ u : (ZMod n)ˣ, ((u : ZMod n)^2).val = a := by
  simp [unitValues]

private theorem unitValues_card (n : ℕ) [NeZero n] [IsCyclic (ZMod n)ˣ] (hn : 2 < n) :
    (unitValues n).card = n.totient/2 := by
  classical
  let S := (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).range
  let val : S → ℕ := fun u => u.val.val.val
  have injective : Function.Injective val :=
    fun _ _ h => Subtype.ext (Units.ext (ZMod.val_injective n h))
  have he : Finset.univ.image val = unitValues n := by
    ext x
    rw [mem_unitValues]
    constructor
    · intro h
      obtain ⟨⟨u,⟨v,hv⟩⟩, _, hvx⟩ := Finset.mem_image.mp h
      exact ⟨v, by simpa [val, ← hv] using hvx⟩
    · rintro ⟨u, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨u^2,u,rfl⟩,Finset.mem_univ _,rfl⟩
  rw [← he, Finset.card_image_of_injective _ injective, Finset.card_univ]
  change Fintype.card S = _
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).range = _
  rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.gcd_eq_right (even_iff_two_dvd.mp (Nat.totient_even hn))]

/-- The unit-square and scaled nonunit-square partition on the original finite set.
The approach also appears in Left to Solve PR 9720, building on HudZah's count. -/
theorem residueCount_prime_power_step {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    residueCount (p^(e+2)) = residueCount (p^e) + p^(e+1)*(p-1)/2 := by
  classical
  let n := p^(e+2)
  have hn : 0 < n := pow_pos hp.pos _
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : IsCyclic (ZMod n)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 _
  let scale := fun a : ℕ => p^2*a
  have reduce_square (x : ℕ) : (p*x)^2 % n = scale (x^2 % p^e) := by
    rw [show n = p^2*p^e by dsimp [n]; ring, mul_pow, Nat.mul_mod_mul_left]
  let nonunit := (representatives (p^e)).image scale
  have square_set : representatives n = nonunit ∪ unitValues n := by
    ext a
    rw [Finset.mem_union, mem_unitValues, mem_representatives hn]
    constructor
    · rintro ⟨x,rfl⟩
      by_cases hx : p ∣ x
      · obtain ⟨b,rfl⟩ := hx
        rw [reduce_square]
        exact Or.inl (Finset.mem_image.mpr ⟨_, (mem_representatives (pow_pos hp.pos _)).mpr ⟨b,rfl⟩, rfl⟩)
      · have iu : IsUnit (x : ZMod n) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).2 hx
        exact Or.inr ⟨iu.unit, by rw [IsUnit.unit_spec, ← Nat.cast_pow, ZMod.val_natCast]⟩
    · rintro (ha | ⟨u,rfl⟩)
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b,rfl⟩ := (mem_representatives (pow_pos hp.pos _)).mp ht
        exact ⟨p*b, reduce_square b⟩
      · exact ⟨u.val.val, by rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩
  have hd : Disjoint nonunit (unitValues n) := Finset.disjoint_left.mpr (by
    intro a hna hua
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hna
    obtain ⟨u,hu⟩ := mem_unitValues.mp hua
    have hunit : IsUnit ((scale t : ℕ) : ZMod n) := by
      rw [← hu, ZMod.natCast_zmod_val]
      exact u.isUnit.pow _
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mp hunit
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)))
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hngt : 2 < n := hpgt.trans_le (Nat.le_pow (by omega : 0 < e+2))
  have hc (m : ℕ) (hm : 0 < m) : residueCount m = (representatives m).card := by
    simp [residueCount, representatives, hm.ne']
  change residueCount n = _
  rw [hc n hn, square_set, Finset.card_union_of_disjoint hd, unitValues_card n hngt]
  rw [show nonunit.card = residueCount (p^e) by
    rw [hc (p^e) (pow_pos hp.pos _), Finset.card_image_of_injective _]
    exact fun a b hab => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hab]
  dsimp [n]
  rw [Nat.totient_prime_pow_succ hp]

/-- Closed odd-prime-power count, as an integer equality without division. -/
theorem residueCount_odd_prime_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    2*(p+1)*residueCount (p^e) = p^(e+1) + (if Even e then p+2 else 2*p+1) := by
  have hp2 : p ≠ 2 := by obtain ⟨j,hj⟩ := ho; omega
  have hsub : p-1+1 = p := Nat.sub_add_cancel hp.one_lt.le
  induction e using Nat.twoStepInduction with
  | zero =>
    have h1 : residueCount 1 = 1 := by decide
    simp [h1]
    ring
  | one =>
    have hcount : 2*residueCount p = p+1 := by
      rw [residueCount_odd_prime hp ho]
      obtain ⟨j,hj⟩ := ho
      omega
    simp only [pow_one, Nat.reduceAdd, Nat.not_even_one, ite_false]
    calc
      _ = (p+1)*(2*residueCount p) := by ring
      _ = p^2+(2*p+1) := by rw [hcount]; ring
  | more e ih _ =>
    have hdiv : 2 ∣ p^(e+1)*(p-1) := by
      have hEven : Even (p-1) := by
        obtain ⟨j,hj⟩ := ho
        exact ⟨j, by omega⟩
      exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hEven) _
    have hEven : Even (e+2) ↔ Even e := by simp [Nat.even_add]
    have hsquare : 1+(p+1)*(p-1) = p^2 := by
      generalize p-1 = z at hsub ⊢
      rw [← hsub]
      ring
    rw [if_congr hEven rfl rfl, residueCount_prime_power_step hp hp2]
    calc
      _ = 2*(p+1)*residueCount (p^e) + (p+1)*(2*((p^(e+1)*(p-1))/2)) := by ring
      _ = p^(e+1) + (if Even e then p+2 else 2*p+1) + (p+1)*(p^(e+1)*(p-1)) := by
        rw [ih, Nat.mul_div_cancel' hdiv]
      _ = p^(e+1)*(1+(p+1)*(p-1)) + (if Even e then p+2 else 2*p+1) := by ring
      _ = _ := by rw [hsquare, ← pow_add]

#print axioms residueCount_prime_power_step
#print axioms residueCount_odd_prime_power
#print axioms residueCount_dvd_iff_pell
end Ordowski224
