import Ordowski224PellApplication
import Mathlib.Data.Int.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs

set_option autoImplicit false

namespace Ordowski224.PellCertificate

/-- A congruence, or its negation, on one coordinate of a norm point. -/
structure Guard where
  modulus : ℤ
  second : Bool
  residue : ℤ
  equal : Bool
deriving Repr

def Guard.test (g : Guard) (z : Point) : Bool :=
  ((if g.second then z.2 else z.1) % g.modulus == g.residue) == g.equal

def Reduce (m : ℤ) (z : Point) : Point := (z.1 % m, z.2 % m)

def ModAdvance (k u v m : ℤ) (z : Point) : Point := Reduce m (Advance k u v z)

theorem reduce_advance (k u v m : ℤ) (z : Point) :
    Reduce m (Advance k u v z) = ModAdvance k u v m (Reduce m z) := by
  rcases z with ⟨x,y⟩
  apply Prod.ext <;> dsimp [ModAdvance, Reduce, Advance]
  · exact (((Int.ModEq.refl u).mul (Int.mod_modEq x m)).add
      ((Int.ModEq.refl (k*v)).mul (Int.mod_modEq y m))).symm
  · exact (((Int.ModEq.refl v).mul (Int.mod_modEq x m)).add
      ((Int.ModEq.refl u).mul (Int.mod_modEq y m))).symm

theorem reduce_iterate (k u v m : ℤ) (z : Point) (j : ℕ) :
    Reduce m ((Advance k u v)^[j] z) = (ModAdvance k u v m)^[j] (Reduce m z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    rw [reduce_advance, ih]

theorem test_reduce (g : Guard) (z : Point) : g.test (Reduce g.modulus z) = g.test z := by
  cases g with
  | mk m second r eq =>
    cases second <;> simp [Guard.test, Reduce]

private def IndexedOrbit (f : Point → Point) (z : Point) (start : ℕ) : ℕ → List (ℕ × Point)
  | 0 => []
  | fuel+1 => (start,z) :: IndexedOrbit f (f z) (start+1) fuel

private theorem indexed_iterate_mem (f : Point → Point) (z : Point) (start : ℕ)
    {j fuel : ℕ} (hj : j < fuel) : (start+j,f^[j] z) ∈ IndexedOrbit f z start fuel := by
  induction fuel generalizing z start j with
  | zero => omega
  | succ fuel ih =>
    cases j with
    | zero => simp [IndexedOrbit]
    | succ j =>
      rw [IndexedOrbit, Function.iterate_succ_apply]
      apply List.mem_cons_of_mem
      have he : start+(j+1) = start+1+j := by omega
      rw [he]
      apply ih
      omega

/-- A proposed period and a superset of the permitted index residues. -/
structure CycleData where
  period : ℕ
  allowed : List ℕ
deriving Repr

def CheckCycle (k u v : ℤ) (seed : Point) (d : ℕ) (g : Guard) (data : CycleData) : Bool :=
  let step := ModAdvance k u v g.modulus
  let start := Reduce g.modulus seed
  (decide (0 < data.period ∧ d ∣ data.period) &&
    decide ((step^[data.period]) start = start)) &&
    (IndexedOrbit step start 0 data.period).all fun (j,z) =>
      !g.test z || data.allowed.contains (j % d)

theorem checked_cycle_allowed {k u v : ℤ} {seed : Point} {d : ℕ} {g : Guard} {data : CycleData}
    (hc : CheckCycle k u v seed d g data = true) (j : ℕ)
    (hg : g.test ((Advance k u v)^[j] seed) = true) : j % d ∈ data.allowed := by
  have hc' := Bool.and_eq_true_iff.mp hc
  have h := Bool.and_eq_true_iff.mp hc'.1
  obtain ⟨hperiod, hd⟩ : 0 < data.period ∧ d ∣ data.period := of_decide_eq_true h.1
  let f := ModAdvance k u v g.modulus
  let start := Reduce g.modulus seed
  have hperiodic : Function.IsPeriodicPt f data.period start := of_decide_eq_true h.2
  have hm : (j % data.period, f^[j % data.period] start) ∈
      IndexedOrbit f start 0 data.period := by
    simpa using indexed_iterate_mem f start 0 (Nat.mod_lt j hperiod)
  have ha := List.all_eq_true.mp hc'.2 _ hm
  have hgs : g.test (f^[j % data.period] start) = true := by
    rw [hperiodic.iterate_mod_apply, ← reduce_iterate, test_reduce]
    exact hg
  simpa [hgs, Nat.mod_mod_of_dvd _ hd] using ha

/-- Independently check cycles and the intersection of their allowed phase masks. -/
def CheckObstruction (k u v : ℤ) (seed : Point) (d : ℕ)
    (cycles : List (Guard × CycleData)) : Bool :=
  (decide (0 < d) && cycles.all (fun pair => CheckCycle k u v seed d pair.1 pair.2)) &&
    (List.range d).all fun r => !(cycles.all fun pair => pair.2.allowed.contains r)

theorem checked_obstruction {k u v : ℤ} {seed : Point} {d : ℕ}
    {cycles : List (Guard × CycleData)} (hc : CheckObstruction k u v seed d cycles = true)
    (j : ℕ) (h : ∀ pair ∈ cycles, pair.1.test ((Advance k u v)^[j] seed) = true) : False := by
  have hc' := Bool.and_eq_true_iff.mp hc
  have hd := Bool.and_eq_true_iff.mp hc'.1
  have hdp : 0 < d := of_decide_eq_true hd.1
  have ha : (cycles.all fun pair => pair.2.allowed.contains (j % d)) = true := by
    apply List.all_eq_true.mpr
    intro pair hp
    apply List.contains_iff_mem.mpr
    exact checked_cycle_allowed (List.all_eq_true.mp hd.2 pair hp) j (h pair hp)
  have hno := List.all_eq_true.mp hc'.2 _ (List.mem_range.mpr (Nat.mod_lt j hdp))
  change (!(cycles.all fun pair => pair.2.allowed.contains (j%d))) = true at hno
  rw [ha] at hno
  contradiction

#print axioms reduce_iterate
#print axioms checked_cycle_allowed
#print axioms checked_obstruction


inductive GuardKind where
  | pSquare
  | qFactor
  | qCount
  | noEarlier (prime : ℕ)
  | rFactor
deriving Repr

def GuardKind.guard (kind : GuardKind) (row : Prefix) (r : ℕ) : Guard :=
  match kind with
  | .pSquare => ⟨(row.p:ℤ)^2,false,0,true⟩
  | .qFactor => ⟨row.q,false,0,true⟩
  | .qCount => ⟨(row.q:ℤ)+1,true,row.q,true⟩
  | .noEarlier ell => ⟨ell,false,0,false⟩
  | .rFactor => ⟨r,false,0,true⟩

def GuardKind.valid (kind : GuardKind) (row : Prefix) (r : ℕ) : Bool :=
  match kind with
  | .noEarlier ell => decide (ell.Prime ∧ ell ≠ 2 ∧ ell ≠ row.p ∧ ell < row.q)
  | .rFactor => decide (0 < r)
  | _ => true

structure ObstructionData where
  phase : ℕ
  cycles : List (GuardKind × CycleData)
deriving Repr

def CheckRowObstruction (k u v : ℤ) (seed : Point) (row : Prefix) (r : ℕ)
    (proof : ObstructionData) : Bool :=
  (proof.cycles.all fun pair => pair.1.valid row r) &&
    CheckObstruction k u v seed proof.phase
      (proof.cycles.map fun pair => (pair.1.guard row r,pair.2))

theorem checked_row_obstruction {k u v : ℤ} {seed : Point} {row : Prefix}
    {r : ℕ} {proof : ObstructionData}
    (hc : CheckRowObstruction k u v seed row r proof = true) (j : ℕ)
    (h : ∀ (kind : GuardKind), kind.valid row r = true → (kind.guard row r).test ((Advance k u v)^[j] seed) = true) :
    False := by
  have hcheck := Bool.and_eq_true_iff.mp hc
  apply checked_obstruction hcheck.2 j
  intro pair hm
  obtain ⟨entry,hem,rfl⟩ := List.mem_map.mp hm
  exact h _ (List.all_eq_true.mp hcheck.1 entry hem)

inductive RowPlan where
  | entire (proof : ObstructionData)
  | byPrime (cases : List (ℕ × ObstructionData))
  | outside
deriving Repr

/-- The third-prime branch verifies its own finite prime domain. -/
def CheckRowPlan (k u v : ℤ) (seed : Point) (row : Prefix) (plan : RowPlan) : Bool :=
  match plan with
  | .entire proof => CheckRowObstruction k u v seed row 0 proof
  | .byPrime cases =>
    decide (0 < row.cap) && (List.range (row.cap+1-row.q)).all fun offset =>
      let r := row.q+offset
      !(decide (row.q < r ∧ r.Prime)) ||
        cases.any (fun pair => (pair.1 == r) && CheckRowObstruction k u v seed row r pair.2)
  | .outside => false

theorem checked_plan_excludes {k u v : ℤ} {seed : Point} {row : Prefix}
    {r : ℕ} {plan : RowPlan} (hc : CheckRowPlan k u v seed row plan = true) (j : ℕ)
    (hr : r.Prime) (hqr : row.q < r) (hcap : row.cap = 0 ∨ r ≤ row.cap)
    (hbase : ∀ (kind : GuardKind), kind.valid row 0 = true → (kind.guard row 0).test ((Advance k u v)^[j] seed) = true)
    (hthird : ∀ (kind : GuardKind), kind.valid row r = true → (kind.guard row r).test ((Advance k u v)^[j] seed) = true) :
    False := by
  cases plan with
  | entire proof => exact checked_row_obstruction hc j hbase
  | outside => contradiction
  | byPrime cases =>
    have hchecked := Bool.and_eq_true_iff.mp hc
    have hpos : 0 < row.cap := of_decide_eq_true hchecked.1
    have hcap' : r ≤ row.cap := hcap.resolve_left (by omega)
    have hm : r-row.q ∈ List.range (row.cap+1-row.q) := List.mem_range.mpr (by omega)
    have hh := List.all_eq_true.mp hchecked.2 _ hm
    have he : row.q+(r-row.q) = r := by omega
    simp [he, hr, hqr] at hh
    obtain ⟨proof, _, hproof⟩ := hh
    exact checked_row_obstruction hproof j hthird

/-- Match exactly one certificate to each entry of a finite input list. -/
def CheckEach {α β : Type} (check : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x::xs, y::ys => check x y && CheckEach check xs ys
  | _, _ => false

theorem witness_of_check_each {α β : Type} {check : α → β → Bool}
    {inputs : List α} {witnesses : List β} (hc : CheckEach check inputs witnesses = true)
    {x : α} (hx : x ∈ inputs) : ∃ w, check x w = true := by
  induction inputs generalizing witnesses with
  | nil => simp at hx
  | cons a rest ih =>
    cases witnesses with
    | nil => contradiction
    | cons b bs =>
      have h := Bool.and_eq_true_iff.mp hc
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨b,h.1⟩
      · exact ih h.2 hm

def CheckModularTable (k u v : ℤ) (seeds : List Point) (rows : List Prefix)
    (proofs : List (List RowPlan)) : Bool :=
  CheckEach (fun seed => CheckEach (CheckRowPlan k u v seed) rows) seeds proofs

theorem checked_modular_table {k u v : ℤ} {seeds : List Point} {rows : List Prefix}
    {proofs : List (List RowPlan)} (hc : CheckModularTable k u v seeds rows proofs = true)
    {seed : Point} (hseed : seed ∈ seeds) {row : Prefix} (hrow : row ∈ rows) :
    ∃ plan, CheckRowPlan k u v seed row plan = true := by
  obtain ⟨w,h⟩ := witness_of_check_each hc hseed
  exact witness_of_check_each h hrow

#print axioms checked_plan_excludes
#print axioms checked_modular_table


private theorem q_count_mod {p q r s a c d n : ℕ} (hform : n = p^a*q*r^c*s^d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    (2*(residueCount n:ℤ)-1) % ((q:ℤ)+1) = q := by
  let core := p^a*r^c*s^d
  have he : n = q*core := by dsimp [core]; rw [hform]; ring
  have hcop : q.Coprime core :=
    (((Nat.coprime_primes hq hp).mpr (by omega)).pow_right a |>.mul_right
      (((Nat.coprime_primes hq hr).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes hq hs).mpr (by omega)).pow_right d)
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : NeZero core := ⟨(mul_pos (mul_pos (pow_pos hp.pos _) (pow_pos hr.pos _))
    (pow_pos hs.pos _)).ne'⟩
  have hodd := hq.odd_of_ne_two (by have := hp.two_le; omega)
  have htwice : 2*(residueCount q:ℤ) = (q:ℤ)+1 := by
    have hnat : 2*residueCount q = q+1 := by
      rw [residueCount_odd_prime hq hodd]
      obtain ⟨z,hz⟩ := hodd
      omega
    exact_mod_cast hnat
  have hEq : 2*(residueCount n:ℤ)-1 = ((q:ℤ)+1)*((residueCount core:ℤ)-1)+q := by
    rw [he, residueCount_mul hcop]
    push_cast
    linear_combination (residueCount core:ℤ)*htwice
  have hq0 : (0:ℤ) ≤ q := by positivity
  rw [hEq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hq0 (by omega)]

private theorem no_earlier_factor {ell p q r s a c d n : ℕ}
    (hform : n = p^a*q*r^c*s^d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q < r) (hrs : r < s)
    (hl : ell.Prime) (hl2 : ell ≠ 2) (hlp : ell ≠ p) (hlq : ell < q) :
    ¬ (ell:ℤ) ∣ 2*(n:ℤ) := by
  have hnd (t : ℕ) (ht : t.Prime) (hne : ell ≠ t) : ¬ ell ∣ t :=
    (hl.coprime_iff_not_dvd).mp ((Nat.coprime_primes hl ht).mpr hne)
  intro h
  have hh : ell ∣ 2*n := by exact_mod_cast h
  rcases (Nat.Prime.dvd_mul hl).mp hh with h | h
  · exact hnd 2 Nat.prime_two hl2 h
  · rw [hform] at h
    rcases (Nat.Prime.dvd_mul hl).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
        · exact hnd p hp hlp (hl.dvd_of_dvd_pow h)
        · exact hnd q hq (by omega) h
      · exact hnd r hr (by omega) (hl.dvd_of_dvd_pow h)
    · exact hnd s hs (by omega) (hl.dvd_of_dvd_pow h)

/-- Every permitted guard describes a necessary congruence of the original factorization. -/
theorem second_simple_guard {p q r s a c d n cap third : ℕ}
    (hform : n = p^a*q*r^c*s^d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 2 ≤ a) (hc : 2 ≤ c)
    (hchoice : third = 0 ∨ third = r) (kind : GuardKind)
    (hvalid : kind.valid ⟨p,q,cap⟩ third = true) :
    (kind.guard ⟨p,q,cap⟩ third).test (2*(n:ℤ),2*(residueCount n:ℤ)-1) = true := by
  have h := second_simple_witness (cap := cap) hform hp hq hr hs hpq hqr hrs ha hc
  cases kind with
  | pSquare =>
    have hd : (p:ℤ)^2 ∣ 2*(n:ℤ) := (dvd_mul_left _ _).trans h.1.1
    simp [GuardKind.guard, Guard.test, Int.emod_eq_zero_of_dvd hd]
  | qFactor =>
    have hd : (q:ℤ) ∣ 2*(n:ℤ) := (dvd_mul_left _ _).trans h.1.2.1
    simp [GuardKind.guard, Guard.test, Int.emod_eq_zero_of_dvd hd]
  | qCount =>
    simp [GuardKind.guard, Guard.test, q_count_mod hform hp hq hr hs hpq hqr hrs]
  | noEarlier ell =>
    obtain ⟨hprime,hne2,hnep,hlt⟩ : ell.Prime ∧ ell ≠ 2 ∧ ell ≠ p ∧ ell < q :=
      of_decide_eq_true hvalid
    have hn : (2*(n:ℤ)) % (ell:ℤ) ≠ 0 := fun h =>
      no_earlier_factor hform hp hq hr hs hqr hrs hprime hne2 hnep hlt (Int.dvd_of_emod_eq_zero h)
    simp [GuardKind.guard, Guard.test, hn]
  | rFactor =>
    have hpositive : 0 < third := of_decide_eq_true hvalid
    have he : third = r := hchoice.resolve_left (by omega)
    subst third
    have hd : (r:ℤ) ∣ 2*(n:ℤ) := (dvd_pow_self (r:ℤ) (by decide : 2 ≠ 0)).trans
      ((dvd_mul_left _ _).trans h.2.2.2.2)
    simp [GuardKind.guard, Guard.test, Int.emod_eq_zero_of_dvd hd]

/-- Exclude a certified factorization over every positive height. -/
theorem second_simple_modular_exclusion {k u v : ℤ} {kn p q r s a c d n cap : ℕ}
    {bands : List Band} {seeds : List Point} {rows : List Prefix} {proofs : List (List RowPlan)}
    (hk : 4 < k) (hkn : (kn:ℤ) = k) (hu : 1 < u) (hv : 0 < v)
    (hunit : u^2-k*v^2 = 1) (hbands : CheckBandSeeds k u v bands seeds = true)
    (hplan : CheckModularTable k u v seeds rows proofs = true)
    (hform : n = p^a*q*r^c*s^d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 2 ≤ a) (hc : 2 ≤ c)
    (hrow : (⟨p,q,cap⟩ : Prefix) ∈ rows) (hcap : cap = 0 ∨ r ≤ cap)
    (hquotient : n^2-1 = kn*residueCount n*(residueCount n-1)) : False := by
  let z : Point := (2*(n:ℤ),2*(residueCount n:ℤ)-1)
  have hheight : (2*(residueCount n:ℤ)-1) < 2*(residueCount n:ℤ) := by omega
  obtain ⟨parts,_,_⟩ := second_simple_point (cap := cap)
    hform hp hq hr hs hpq hqr hrs ha hc hquotient hheight
  have hn : Norm k z = 4-k := by rw [← hkn]; exact parts.2.2.1
  obtain ⟨seed, hseed, j, _, hj⟩ := orbit_complete hk hu hv hunit z parts.1 parts.2.1 hn
  have hm := checked_band_seed_coverage hk hu hv hunit hbands hseed
  obtain ⟨plan,hpcheck⟩ := checked_modular_table hplan hm hrow
  refine checked_plan_excludes hpcheck j hr hqr hcap ?_ ?_
  · intro kind hkind
    rw [hj]
    exact second_simple_guard hform hp hq hr hs hpq hqr hrs ha hc (Or.inl rfl) kind hkind
  · intro kind hkind
    rw [hj]
    exact second_simple_guard hform hp hq hr hs hpq hqr hrs ha hc (Or.inr rfl) kind hkind

#print axioms second_simple_guard
#print axioms second_simple_modular_exclusion

def coarseQ337 : ℕ → ℕ
  | 3 => 50
  | 5 => 103
  | 7 => 254
  | 11 => 19
  | 13 => 15
  | _ => 0

/-- Zero encodes a row whose whole orbit is excluded without checking the third prime. -/
def coarseR337 (p q : ℕ) : ℕ :=
  if p = 3 ∧ q = 19 then 27 else
  if p = 3 ∧ q = 31 then 38 else
  if p = 5 ∧ q = 61 then 76 else 0

def CoarseRows337 : List Prefix :=
  [3,5,7,11,13].flatMap fun p =>
    (List.range (coarseQ337 p+1)).filterMap fun q =>
      if p < q ∧ q.Prime then some ⟨p,q,coarseR337 p q⟩ else none

theorem mem_coarse_rows337 {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp15 : p < 15)
    (hpq : p < q) (hq : q.Prime) (hqcap : q ≤ coarseQ337 p) :
    (⟨p,q,coarseR337 p q⟩ : Prefix) ∈ CoarseRows337 := by
  have hpList : p ∈ [3,5,7,11,13] := by
    have he : (List.range 15).filter (fun t => decide (t.Prime ∧ t ≠ 2)) = [3,5,7,11,13] := by
      decide +kernel
    rw [← he]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hp15, decide_eq_true ⟨hp,hp2⟩⟩
  apply List.mem_flatMap.mpr
  exact ⟨p,hpList,List.mem_filterMap.mpr ⟨q,List.mem_range.mpr (by omega),by simp [hpq,hq]⟩⟩

#print axioms mem_coarse_rows337

end Ordowski224.PellCertificate
