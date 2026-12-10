import Ordowski224PellModular
import Ordowski224AlignedDivisors

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

namespace Ordowski224

open PellCertificate

private def unit1822X : ℤ := 371368817235398339023103
private def unit1822Y : ℤ := 8700240303998557258992

private theorem unit1822_norm : unit1822X^2-1822*unit1822Y^2 = 1 := by decide +kernel

private def bands1822 : List Band := [
  ⟨43, 1, 42, 1, 3, 43⟩,
  ⟨128, 3, 43, 1, 16, 44⟩,
  ⟨683, 16, 128, 3, 19, 44⟩,
  ⟨811, 19, 683, 16, 73, 44⟩,
  ⟨3116, 73, 811, 19, 311, 44⟩,
  ⟨13275, 311, 3116, 73, 695, 44⟩,
  ⟨29666, 695, 13275, 311, 9346, 44⟩,
  ⟨398933, 9346, 29666, 695, 10041, 44⟩,
  ⟨428599, 10041, 398933, 9346, 39469, 44⟩,
  ⟨1684730, 39469, 428599, 10041, 49510, 43⟩,
  ⟨2113329, 49510, 1684730, 39469, 88979, 44⟩,
  ⟨3798059, 88979, 2113329, 49510, 316447, 44⟩,
  ⟨13507506, 316447, 3798059, 88979, 405426, 43⟩,
  ⟨17305565, 405426, 13507506, 316447, 721873, 44⟩,
  ⟨30813071, 721873, 17305565, 405426, 19895997, 44⟩,
  ⟨849258482, 19895997, 30813071, 721873, 20617870, 44⟩,
  ⟨880071553, 20617870, 849258482, 19895997, 184838957, 44⟩,
  ⟨7889830906, 184838957, 880071553, 20617870, 205456827, 43⟩,
  ⟨8769902459, 205456827, 7889830906, 184838957, 390295784, 44⟩,
  ⟨16659733365, 390295784, 8769902459, 205456827, 4498710451, 44⟩,
  ⟨192026969474, 4498710451, 16659733365, 390295784, 4889006235, 43⟩,
  ⟨208686702839, 4889006235, 192026969474, 4498710451, 14276722921, 44⟩,
  ⟨609400375152, 14276722921, 208686702839, 4889006235, 604511368917, 44⟩,
  ⟨25803502459223, 604511368917, 609400375152, 14276722921, 1223299460755, 43⟩,
  ⟨52216405293598, 1223299460755, 25803502459223, 604511368917, 1827810829672, 44⟩,
  ⟨78019907752821, 1827810829672, 52216405293598, 1223299460755, 21329218587147, 44⟩,
  ⟨910435390574629, 21329218587147, 78019907752821, 1827810829672, 23157029416819, 43⟩,
  ⟨988455298327450, 23157029416819, 910435390574629, 21329218587147, 44486248003966, 44⟩,
  ⟨1898890688902079, 44486248003966, 988455298327450, 23157029416819, 379047013448547, 44⟩,
  ⟨16179580809544082, 379047013448547, 1898890688902079, 44486248003966, 423533261452513, 44⟩,
  ⟨18078471498446161, 423533261452513, 16179580809544082, 379047013448547, 11814445072666398, 44⟩,
  ⟨504298311267590429, 11814445072666398, 18078471498446161, 423533261452513, 12237978334118911, 43⟩,
  ⟨522376782766036590, 12237978334118911, 504298311267590429, 11814445072666398, 24052423406785309, 44⟩,
  ⟨1026675094033627019, 24052423406785309, 522376782766036590, 12237978334118911, 84395248554474838, 44⟩,
  ⟨3602402064866917647, 84395248554474838, 1026675094033627019, 24052423406785309, 108447671961260147, 43⟩,
  ⟨4629077158900544666, 108447671961260147, 3602402064866917647, 84395248554474838, 192842920515734985, 44⟩,
  ⟨8231479223767462313, 192842920515734985, 4629077158900544666, 108447671961260147, 686976433508465102, 44⟩,
  ⟨29323514830202931605, 686976433508465102, 8231479223767462313, 192842920515734985, 879819354024200087, 44⟩,
  ⟨37554994053970393918, 879819354024200087, 29323514830202931605, 686976433508465102, 12124628035823066233, 44⟩,
  ⟨517538437531818052539, 12124628035823066233, 37554994053970393918, 879819354024200087, 25129075425670332553, 44⟩,
  ⟨1072631869117606498996, 25129075425670332553, 517538437531818052539, 12124628035823066233, 112640929738504396445, 44⟩,
  ⟨4808065914002244048523, 112640929738504396445, 1072631869117606498996, 25129075425670332553, 363051864641183521888, 44⟩,
  ⟨15496829611124338644565, 363051864641183521888, 4808065914002244048523, 112640929738504396445, 475692794379687918333, 44⟩,
  ⟨20304895525126582693088, 475692794379687918333, 15496829611124338644565, 363051864641183521888, 2741515836539623113553, 44⟩,
  ⟨117021307236757252110005, 2741515836539623113553, 20304895525126582693088, 475692794379687918333, 5958724467458934145439, 43⟩,
  ⟨254347509998641086913098, 5958724467458934145439, 117021307236757252110005, 2741515836539623113553, 8700240303998557258992, 44⟩,
  ⟨371368817235398339023103, 8700240303998557258992, 254347509998641086913098, 5958724467458934145439, 371368817235398339023103, 43⟩]

private def seeds1822 : List Point := [
  (2, 1),
  (43891978, 1028279),
  (13108634082, 307102431),
  (25752054161807298, 603306064298049),
  (7691023969502979562, 180181408920163561),
  (15109100199414574647837218, 353968336627401224505119)]

private theorem complete_seeds1822 :
    CheckBandSeeds 1822 unit1822X unit1822Y bands1822 seeds1822 = true := by decide +kernel

private def cycles1822 (seed : Point) : ℕ × List (Guard × CycleData) :=
  if seed.1 % 3 ≠ 0 then (1, [(⟨3, false, 0, true⟩, ⟨2, []⟩)])
  else if seed.1 = 13108634082 then
    (6, [(⟨27, false, 0, true⟩, ⟨6, [0,3]⟩), (⟨46, true, 45, true⟩, ⟨12, [2]⟩)])
  else
    (6, [(⟨27, false, 0, true⟩, ⟨6, [2,5]⟩), (⟨46, true, 45, true⟩, ⟨12, [3]⟩)])

private theorem cycles1822_checked : seeds1822.all (fun seed =>
    CheckObstruction 1822 unit1822X unit1822Y seed (cycles1822 seed).1 (cycles1822 seed).2) = true := by
  decide +kernel

theorem quotient1822_norm_excluded_of_count23 {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hx27 : x % 27 = 0) (hy46 : y % 46 = 45) : Norm 1822 (x,y) ≠ 4-1822 := by
  intro hn
  have hk : (4:ℤ) < 1822 := by norm_num
  have hu : 1 < unit1822X := by decide
  have hv : 0 < unit1822Y := by decide
  obtain ⟨seed, hseed, j, _, heq⟩ := orbit_complete hk hu hv unit1822_norm (x,y) hx hy hn
  have hmem := checked_band_seed_coverage hk hu hv unit1822_norm complete_seeds1822 hseed
  have hc := List.all_eq_true.mp cycles1822_checked seed hmem
  have hx3 : x % 3 = 0 := by omega
  have hg : ∀ pair ∈ (cycles1822 seed).2, pair.1.test (x,y) = true := by
    unfold cycles1822
    split
    · intro pair hpair
      simp at hpair
      subst pair
      simp [Guard.test,hx3]
    · split <;> intro pair hpair <;> simp at hpair <;>
        rcases hpair with h|h <;> subst pair <;> simp [Guard.test,hx27,hy46]
  rw [←heq] at hg
  exact checked_obstruction hc j hg

/-- Exact quotient 1822 is impossible if 27 divides the modulus and the count is a multiple of 23. -/
theorem quotient1822_excluded_of_count23 {n A : ℤ} (hn : 0 < n) (hA : 0 < A)
    (hn27 : 27 ∣ n) (hA23 : 23 ∣ A) : n^2-1 ≠ 1822*A*(A-1) := by
  intro heq
  have hx27 : (2*n)%27 = 0 := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hn27 2)
  have hy46 : (2*A-1)%46 = 45 := by obtain ⟨c,hc⟩ := hA23; omega
  exact quotient1822_norm_excluded_of_count23 (by omega) (by omega) hx27 hy46
    (norm_ordowski_iff.mpr heq)

private theorem anchor_count23_period (j e c : ℕ)
    (hc : 3^(e+1)+c ≡ 0 [MOD 184]) : 184 ∣ 3^(22*j+e+1)+c := by
  apply Nat.modEq_zero_iff_dvd.mp
  have h22 : 3^22 ≡ 1 [MOD 184] := by decide +kernel
  calc
    3^(22*j+e+1)+c = (3^22)^j*3^(e+1)+c := by
      rw [show 22*j+e+1 = 22*j+(e+1) by omega,pow_add,pow_mul]
    _ ≡ 1^j*3^(e+1)+c [MOD 184] := ((h22.pow j).mul (Nat.ModEq.refl _)).add (Nat.ModEq.refl _)
    _ ≡ 0 [MOD 184] := by simpa using hc

theorem prime_power_count23_of_exponent {a : ℕ} (ha : a % 22 = 5 ∨ a % 22 = 8) :
    23 ∣ residueCount (3^a) := by
  have hCount := residueCount_odd_prime_power (p := 3) (by decide) (by decide) a
  change 8*residueCount (3^a) = 3^(a+1)+(if Even a then 5 else 7) at hCount
  have hh : 184 ∣ 8*residueCount (3^a) := by
    rw [hCount]
    rcases ha with ha|ha
    · have he : a = 22*(a/22)+5 := by omega
      have hone : ¬ Even a := by rintro ⟨j,hj⟩; omega
      rw [show (if Even a then 5 else 7) = 7 by simp [hone], he]
      exact anchor_count23_period (a/22) 5 7 (by decide +kernel)
    · have he : a = 22*(a/22)+8 := by omega
      have heven : Even a := ⟨11*(a/22)+4, by omega⟩
      rw [show (if Even a then 5 else 7) = 5 by simp [heven], he]
      exact anchor_count23_period (a/22) 8 5 (by decide +kernel)
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (8:ℕ)) hh

/-- Applies to all factorizations of the cofactor, with no bound on the exponent of 3. -/
theorem quotient1822_anchor_classes_excluded {n m a : ℕ} (hm : 0 < m)
    (hn : n = 3^a*m) (hcop : (3^a).Coprime m) (ha : a % 22 = 5 ∨ a % 22 = 8) :
    n^2-1 ≠ 1822*residueCount n*(residueCount n-1) := by
  intro heq
  have hn0 : 0 < n := by rw [hn]; positivity
  have hA0 := residueCount_pos n
  have ha3 : 3 ≤ a := by omega
  have hn27 : 27 ∣ n := by
    rw [hn,show 27 = 3^3 by decide]
    exact (pow_dvd_pow 3 ha3).trans (dvd_mul_right _ _)
  have h23 : 23 ∣ residueCount n := by
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero (3^a : ℕ) := ⟨by positivity⟩
    rw [hn,residueCount_mul hcop]
    exact (prime_power_count23_of_exponent ha).trans (dvd_mul_right _ _)
  have hn1 : 1 ≤ n^2 := pow_pos hn0 _
  have hZ := congrArg (fun x : ℕ => (x:ℤ)) heq
  push_cast [Nat.cast_sub hn1,Nat.cast_sub hA0] at hZ
  exact quotient1822_excluded_of_count23 (by exact_mod_cast hn0) (by exact_mod_cast hA0)
    (by exact_mod_cast hn27) (by exact_mod_cast h23) hZ

#print axioms quotient1822_norm_excluded_of_count23
#print axioms quotient1822_excluded_of_count23
#print axioms prime_power_count23_of_exponent
#print axioms quotient1822_anchor_classes_excluded

end Ordowski224
