import Ordowski224Quotient1786

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

namespace Ordowski224

open PellCertificate

private theorem checked_guard_excludes_point {k u v : ℤ} {g : Guard} {period : ℕ}
    {bands : List Band} {seeds : List Point}
    (hk : 4 < k) (hu : 1 < u) (hv : 0 < v) (hunit : u^2-k*v^2 = 1)
    (hseeds : CheckBandSeeds k u v bands seeds = true)
    (hcycles : seeds.all (fun seed => CheckCycle k u v seed 1 g ⟨period, []⟩) = true)
    {z : Point} (hx : 0 < z.1) (hy : 0 < z.2) (hg : g.test z = true) : Norm k z ≠ 4-k := by
  intro hn
  obtain ⟨seed, hs, j, _, hiter⟩ := orbit_complete hk hu hv hunit z hx hy hn
  have hmem := checked_band_seed_coverage hk hu hv hunit hseeds hs
  have hcheck := List.all_eq_true.mp hcycles seed hmem
  rw [←hiter] at hg
  exact List.not_mem_nil (checked_cycle_allowed hcheck j hg)

private def bands1543 : List Band := [
  ⟨39, 1, 1, 0, 3, 40⟩,
  ⟨118, 3, 39, 1, 4, 40⟩,
  ⟨157, 4, 118, 3, 7, 40⟩,
  ⟨275, 7, 157, 4, 25, 40⟩,
  ⟨982, 25, 275, 7, 32, 40⟩,
  ⟨1257, 32, 982, 25, 121, 40⟩,
  ⟨4753, 121, 1257, 32, 153, 40⟩,
  ⟨6010, 153, 4753, 121, 886, 41⟩,
  ⟨34803, 886, 6010, 153, 2811, 40⟩,
  ⟨110419, 2811, 34803, 886, 3697, 41⟩,
  ⟨145222, 3697, 110419, 2811, 95236, 41⟩,
  ⟨3740969, 95236, 145222, 3697, 194169, 40⟩,
  ⟨7627160, 194169, 3740969, 95236, 483574, 40⟩,
  ⟨18995289, 483574, 7627160, 194169, 677743, 41⟩,
  ⟨26622449, 677743, 18995289, 483574, 8616490, 41⟩,
  ⟨338464677, 8616490, 26622449, 677743, 17910723, 40⟩,
  ⟨703551803, 17910723, 338464677, 8616490, 26527213, 40⟩,
  ⟨1042016480, 26527213, 703551803, 17910723, 44437936, 40⟩,
  ⟨1745568283, 44437936, 1042016480, 26527213, 70965149, 40⟩,
  ⟨2787584763, 70965149, 1745568283, 44437936, 186368234, 40⟩,
  ⟨7320737809, 186368234, 2787584763, 70965149, 443701617, 40⟩,
  ⟨17429060381, 443701617, 7320737809, 186368234, 630069851, 40⟩,
  ⟨24749798190, 630069851, 17429060381, 443701617, 1073771468, 41⟩,
  ⟨42178858571, 1073771468, 24749798190, 630069851, 9220241595, 41⟩,
  ⟨362180666758, 9220241595, 42178858571, 1073771468, 65615462633, 41⟩,
  ⟨2577443525877, 65615462633, 362180666758, 9220241595, 2568223284282, 41⟩,
  ⟨100882478175961, 2568223284282, 2577443525877, 65615462633, 18043178452607, 41⟩,
  ⟨708754790757604, 18043178452607, 100882478175961, 2568223284282, 146913650905138, 41⟩,
  ⟨5770920804236793, 146913650905138, 708754790757604, 18043178452607, 164956829357745, 40⟩,
  ⟨6479675594994397, 164956829357745, 5770920804236793, 146913650905138, 311870480262883, 40⟩,
  ⟨12250596399231190, 311870480262883, 6479675594994397, 164956829357745, 788697789883511, 40⟩,
  ⟨30980868393456777, 788697789883511, 12250596399231190, 311870480262883, 1889266060029905, 40⟩,
  ⟨74212333186144744, 1889266060029905, 30980868393456777, 788697789883511, 2677963849913416, 40⟩,
  ⟨105193201579601521, 2677963849913416, 74212333186144744, 1889266060029905, 4567229909943321, 40⟩,
  ⟨179405534765746265, 4567229909943321, 105193201579601521, 2677963849913416, 7245193759856737, 40⟩,
  ⟨284598736345347786, 7245193759856737, 179405534765746265, 4567229909943321, 19057617429656795, 41⟩,
  ⟨748603007456441837, 19057617429656795, 284598736345347786, 7245193759856737, 235936602915738277, 41⟩,
  ⟨9267834825822649830, 235936602915738277, 748603007456441837, 19057617429656795, 254994220345395072, 40⟩,
  ⟨10016437833279091667, 254994220345395072, 9267834825822649830, 235936602915738277, 745925043606528421, 40⟩,
  ⟨29300710492380833164, 745925043606528421, 10016437833279091667, 254994220345395072, 1746844307558451914, 41⟩,
  ⟨68617858818040757995, 1746844307558451914, 29300710492380833164, 745925043606528421, 44417032732567826271, 41⟩,
  ⟨1744747180943399783039, 44417032732567826271, 68617858818040757995, 1746844307558451914, 46163877040126278185, 40⟩,
  ⟨1813365039761440541034, 46163877040126278185, 1744747180943399783039, 44417032732567826271, 182908663852946660826, 41⟩,
  ⟨7184842300227721406141, 182908663852946660826, 1813365039761440541034, 46163877040126278185, 960707196304859582315, 40⟩,
  ⟨37737576540900047571739, 960707196304859582315, 7184842300227721406141, 182908663852946660826, 1143615860157806243141, 40⟩,
  ⟨44922418841127768977880, 1143615860157806243141, 37737576540900047571739, 960707196304859582315, 4391554776778278311738, 40⟩,
  ⟨172504833064283354505379, 4391554776778278311738, 44922418841127768977880, 1143615860157806243141, 5535170636936084554879, 40⟩,
  ⟨217427251905411123483259, 5535170636936084554879, 172504833064283354505379, 4391554776778278311738, 20997066687586531976375, 40⟩,
  ⟨824786588780516724955156, 20997066687586531976375, 217427251905411123483259, 5535170636936084554879, 26532237324522616531254, 40⟩,
  ⟨1042213840685927848438415, 26532237324522616531254, 824786588780516724955156, 20997066687586531976375, 47529304012109148507629, 40⟩,
  ⟨1867000429466444573393571, 47529304012109148507629, 1042213840685927848438415, 26532237324522616531254, 169120149360850062054141, 41⟩,
  ⟨6643215129085261568619128, 169120149360850062054141, 1867000429466444573393571, 47529304012109148507629, 6643215129085261568619128, 40⟩]

private def seeds1543 : List Point := [
  (2, 1),
  (313227, 7974),
  (34540053, 879306),
  (5263327298, 133991551),
  (580395697422, 14775467169),
  (8807704923619131, 224222811284130),
  (971240007014876069, 24725415609746510),
  (148000758476817049494, 3767740452891955695),
  (16320285357852964869306, 415474893361136503665),
  (247665960205621122612301307, 6304974830363561444510846)]

private theorem seeds1543_checked : CheckBandSeeds 1543 6643215129085261568619128 169120149360850062054141 bands1543 seeds1543 = true := by
  decide +kernel

private theorem cycles1543_checked : seeds1543.all (fun seed =>
    CheckCycle 1543 6643215129085261568619128 169120149360850062054141 seed 1 ⟨22, true, 21, true⟩ ⟨2, []⟩) = true := by
  decide +kernel

theorem quotient1543_norm_excluded {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hyMod : y % 22 = 21) : Norm 1543 (x,y) ≠ 4-1543 :=
  checked_guard_excludes_point (by decide) (by decide) (by decide) (by decide +kernel)
    seeds1543_checked cycles1543_checked hx hy (by simp [Guard.test,hyMod])

private def bands1750 : List Band := [
  ⟨42, 1, 41, 1, 5, 42⟩,
  ⟨209, 5, 42, 1, 6, 43⟩,
  ⟨251, 6, 209, 5, 251, 42⟩]

private def seeds1750 : List Point := [
  (2, 1),
  (9998, 239)]

private theorem seeds1750_checked : CheckBandSeeds 1750 251 6 bands1750 seeds1750 = true := by
  decide +kernel

private theorem cycles1750_checked : seeds1750.all (fun seed =>
    CheckCycle 1750 251 6 seed 1 ⟨62, true, 61, true⟩ ⟨15, []⟩) = true := by
  decide +kernel

theorem quotient1750_norm_excluded {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hyMod : y % 62 = 61) : Norm 1750 (x,y) ≠ 4-1750 :=
  checked_guard_excludes_point (by decide) (by decide) (by decide) (by decide +kernel)
    seeds1750_checked cycles1750_checked hx hy (by simp [Guard.test,hyMod])

private def bands1813 : List Band := [
  ⟨43, 1, 42, 1, 2, 42⟩,
  ⟨85, 2, 43, 1, 5, 43⟩,
  ⟨213, 5, 85, 2, 7, 43⟩,
  ⟨298, 7, 213, 5, 12, 43⟩,
  ⟨511, 12, 298, 7, 19, 44⟩,
  ⟨809, 19, 511, 12, 126, 44⟩,
  ⟨5365, 126, 809, 19, 271, 44⟩,
  ⟨11539, 271, 5365, 126, 1752, 44⟩,
  ⟨74599, 1752, 11539, 271, 2023, 43⟩,
  ⟨86138, 2023, 74599, 1752, 3775, 43⟩,
  ⟨160737, 3775, 86138, 2023, 5798, 44⟩,
  ⟨246875, 5798, 160737, 3775, 15371, 44⟩,
  ⟨654487, 15371, 246875, 5798, 21169, 43⟩,
  ⟨901362, 21169, 654487, 15371, 36540, 44⟩,
  ⟨1555849, 36540, 901362, 21169, 1555849, 43⟩]

private def seeds1813 : List Point := [
  (2, 1),
  (21758, 511),
  (64678, 1519),
  (63135322, 1482769)]

private theorem seeds1813_checked : CheckBandSeeds 1813 1555849 36540 bands1813 seeds1813 = true := by
  decide +kernel

private theorem cycles1813_checked : seeds1813.all (fun seed =>
    CheckCycle 1813 1555849 36540 seed 1 ⟨9, false, 0, true⟩ ⟨1, []⟩) = true := by
  decide +kernel

theorem quotient1813_norm_excluded {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hxMod : x % 9 = 0) : Norm 1813 (x,y) ≠ 4-1813 :=
  checked_guard_excludes_point (by decide) (by decide) (by decide) (by decide +kernel)
    seeds1813_checked cycles1813_checked hx hy (by simp [Guard.test,hxMod])

private theorem square_count_of_anchor {c u m n : ℕ} (hu : 0 < u) (hm : 0 < m)
    (hcop : u.Coprime m) (hn : n = u*m) (hc : c ∣ residueCount u) : c ∣ residueCount n := by
  have : NeZero u := ⟨hu.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  rw [hn,residueCount_mul hcop]
  exact hc.trans (dvd_mul_right _ _)

private theorem square_count_point {n k : ℕ} (hn : 0 < n)
    (hq : n^2-1 = k*residueCount n*(residueCount n-1)) :
    0 < (2:ℤ)*n ∧ 0 < (2:ℤ)*residueCount n-1 ∧
      Norm k ((2:ℤ)*n,(2:ℤ)*residueCount n-1) = 4-k := by
  have hA := residueCount_pos n
  have hn2 : 1 ≤ n^2 := pow_pos hn _
  have hZ := congrArg (fun x : ℕ => (x:ℤ)) hq
  push_cast [Nat.cast_sub hn2,Nat.cast_sub hA] at hZ
  exact ⟨by omega,by omega,norm_ordowski_iff.mpr hZ⟩

theorem quotient1543_anchor_excluded {n m : ℕ} (hn : n = 3^3*m)
    (hm : 0 < m) (hcop : (3^3).Coprime m) :
    n^2-1 ≠ 1543*residueCount n*(residueCount n-1) := by
  intro hq
  have hpos : 0 < n := by rw [hn]; positivity
  have ha : 11 ∣ residueCount n := square_count_of_anchor (by decide) hm hcop hn (by decide +kernel)
  obtain ⟨hx,hy,hNorm⟩ := square_count_point hpos hq
  have haZ : (11:ℤ) ∣ (residueCount n:ℤ) := by exact_mod_cast ha
  obtain ⟨j,hj⟩ := haZ
  exact quotient1543_norm_excluded hx hy (by omega) hNorm

theorem quotient1750_anchor_excluded {n m : ℕ} (hn : n = 3^4*m)
    (hm : 0 < m) (hcop : (3^4).Coprime m) :
    n^2-1 ≠ 1750*residueCount n*(residueCount n-1) := by
  intro hq
  have hpos : 0 < n := by rw [hn]; positivity
  have ha : 31 ∣ residueCount n := square_count_of_anchor (by decide) hm hcop hn (by decide +kernel)
  obtain ⟨hx,hy,hNorm⟩ := square_count_point hpos hq
  have haZ : (31:ℤ) ∣ (residueCount n:ℤ) := by exact_mod_cast ha
  obtain ⟨j,hj⟩ := haZ
  exact quotient1750_norm_excluded hx hy (by omega) hNorm

theorem quotient1813_excluded_of_nine_dvd {n : ℕ} (hn : 0 < n) (h9 : 9 ∣ n) :
    n^2-1 ≠ 1813*residueCount n*(residueCount n-1) := by
  intro hq
  have h9Z : (9:ℤ) ∣ (n:ℤ) := by exact_mod_cast h9
  obtain ⟨hx,hy,hNorm⟩ := square_count_point hn hq
  exact quotient1813_norm_excluded hx hy
    (Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h9Z 2)) hNorm

private theorem three_cofactor {p q r s b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    0 < p^b*q^c*r^d*s^e ∧ (3:ℕ).Coprime (p^b*q^c*r^d*s^e) := by
  have hc1 := Nat.coprime_primes Nat.prime_three hp |>.mpr (by omega)
  have hc2 := Nat.coprime_primes Nat.prime_three hq |>.mpr (by omega)
  have hc3 := Nat.coprime_primes Nat.prime_three hr |>.mpr (by omega)
  have hc4 := Nat.coprime_primes Nat.prime_three hs |>.mpr (by omega)
  exact ⟨mul_pos (mul_pos (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
    (pow_pos hr.pos _)) (pow_pos hs.pos _),
    (((hc1.pow_right b).mul_right (hc2.pow_right c)).mul_right (hc3.pow_right d)).mul_right (hc4.pow_right e)⟩

/-- Complete exclusion in the five-prime branch with least prime 3 and
second prime at least 9,371. -/
theorem five_with_three_exclusion_9371 {n a p q r s b c d e : ℕ}
    (hform : n = 3^a*p^b*q^c*r^d*s^e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : 9371 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ¬ (residueCount n*(residueCount n-1) ∣ n^2-1) := by
  rintro ⟨k,hquot⟩
  rw [mul_comm,←mul_assoc] at hquot
  let m := p^b*q^c*r^d*s^e
  have hn : n = 3^a*m := by simpa [m,mul_assoc] using hform
  have hmc : 0 < m ∧ (3:ℕ).Coprime m := three_cofactor hp hq hr hs (by omega) hpq hqr hrs
  obtain ⟨hm,hcop⟩ := hmc
  rcases five_with_three_reduction_9371 hform hp hq hr hs hP hpq hqr hrs ha hb hc hd he hquot with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact quotient1543_anchor_excluded hn hm (hcop.pow_left _) hquot
  · exact quotient1786_three_anchor_excluded hn hm (hcop.pow_left _) hquot
  · have hn0 : 0 < n := by rw [hn]; positivity
    have h9 : 9 ∣ n := by rw [hn]; exact (by decide : 9 ∣ 3^6).trans (dvd_mul_right _ _)
    exact quotient1813_excluded_of_nine_dvd hn0 h9 hquot

/-- The exact quotient and anchor exponent of any five-prime candidate
whose least prime is 3 and whose second prime is at least 4076. -/
theorem five_with_three_quotient1822_from4076 {n a p q r s b c d e k : ℕ}
    (hform : n = 3^a*p^b*q^c*r^d*s^e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : 4076 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hquot : n^2-1 = k*residueCount n*(residueCount n-1)) :
    8 ≤ a ∧ k = 1822 := by
  let m := p^b*q^c*r^d*s^e
  have hn : n = 3^a*m := by simpa [m,mul_assoc] using hform
  have hmc : 0 < m ∧ (3:ℕ).Coprime m := three_cofactor hp hq hr hs (by omega) hpq hqr hrs
  obtain ⟨hm,hcop⟩ := hmc
  rcases five_with_three_reduction_4076 hform hp hq hr hs hP hpq hqr hrs ha hb hc hd he hquot with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | h
  · exact (quotient1543_anchor_excluded hn hm (hcop.pow_left _) hquot).elim
  · exact (quotient1750_anchor_excluded hn hm (hcop.pow_left _) hquot).elim
  · exact (quotient1786_three_anchor_excluded hn hm (hcop.pow_left _) hquot).elim
  · have hn0 : 0 < n := by rw [hn]; positivity
    have h9 : 9 ∣ n := by rw [hn]; exact (by decide : 9 ∣ 3^6).trans (dvd_mul_right _ _)
    exact (quotient1813_excluded_of_nine_dvd hn0 h9 hquot).elim
  · exact h

/-- The earlier quotient threshold, retained for existing callers. -/
theorem five_with_three_quotient1822 {n a p q r s b c d e k : ℕ}
    (hform : n = 3^a*p^b*q^c*r^d*s^e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : 4687 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hquot : n^2-1 = k*residueCount n*(residueCount n-1)) :
    8 ≤ a ∧ k = 1822 :=
  five_with_three_quotient1822_from4076 hform hp hq hr hs (by omega) hpq hqr hrs ha hb hc hd he hquot

#print axioms five_with_three_quotient1822_from4076
#print axioms quotient1543_norm_excluded
#print axioms quotient1750_norm_excluded
#print axioms quotient1813_norm_excluded
#print axioms quotient1543_anchor_excluded
#print axioms quotient1750_anchor_excluded
#print axioms quotient1813_excluded_of_nine_dvd
#print axioms five_with_three_exclusion_9371
#print axioms five_with_three_quotient1822

end Ordowski224
