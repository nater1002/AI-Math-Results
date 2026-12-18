import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Ordowski224.PellCertificate

abbrev Point := ℤ × ℤ

def Norm (k : ℤ) (z : Point) : ℤ := z.1^2-k*z.2^2

theorem norm_ordowski_iff {k n a : ℤ} :
    Norm k (2*n,2*a-1) = 4-k ↔ n^2-1 = k*a*(a-1) := by
  dsimp [Norm]
  constructor <;> intro h
  · have h4 : 4 * (n^2-1) = 4 * (k*a*(a-1)) := by linear_combination h
    omega
  · linear_combination 4*h

def Advance (k u v : ℤ) (z : Point) : Point :=
  (u*z.1+k*v*z.2, v*z.1+u*z.2)

def Retreat (k u v : ℤ) (z : Point) : Point :=
  (u*z.1-k*v*z.2, u*z.2-v*z.1)

theorem norm_advance {k u v : ℤ} (z : Point) (huv : u^2-k*v^2 = 1) :
    Norm k (Advance k u v z) = Norm k z := by
  rcases z with ⟨x,y⟩
  dsimp [Norm, Advance]
  linear_combination (x^2-k*y^2)*huv

theorem advance_retreat {k u v : ℤ} (z : Point) (huv : u^2-k*v^2 = 1) :
    Advance k u v (Retreat k u v z) = z := by
  rcases z with ⟨x,y⟩
  apply Prod.ext <;> dsimp [Advance, Retreat]
  · linear_combination x*huv
  · linear_combination y*huv

private theorem norm_retreat {k u v : ℤ} (z : Point) (huv : u^2-k*v^2 = 1) :
    Norm k (Retreat k u v z) = Norm k z := by
  rcases z with ⟨x,y⟩
  dsimp [Norm, Retreat]
  linear_combination (x^2-k*y^2)*huv

def Seed (k u v : ℤ) (z : Point) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ Norm k z = 4-k ∧ (Retreat k u v z).1 ≤ 0

theorem retreat_positive_y {k u v x y : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (hx : 0 < x) (hy : 0 < y) (h : Norm k (x,y) = 4-k)
    (huv : u^2-k*v^2 = 1) : 0 < (Retreat k u v (x,y)).2 := by
  change 0 < u*y-v*x
  have hu0 : 0 < u := by omega
  have hadd : 0 < u*y+v*x := by positivity
  have hprod : (u*y-v*x)*(u*y+v*x) = y^2+v^2*(k-4) := by
    dsimp [Norm] at h
    linear_combination y^2*huv - v^2*h
  have hr : 0 < y^2+v^2*(k-4) := by positivity
  exact pos_of_mul_pos_left (hprod.symm ▸ hr) hadd.le

theorem retreat_y_lt {k u v x y : ℤ} (hu : 1 < u) (hv : 0 < v) (hy : 0 < y)
    (hpos : 0 < (Retreat k u v (x,y)).1) (huv : u^2-k*v^2 = 1) :
    (Retreat k u v (x,y)).2 < y := by
  change 0 < u*x-k*v*y at hpos
  change u*y-v*x < y
  have hu0 : 0 < u := by omega
  have hm := mul_lt_mul_of_pos_left hpos hv
  have he := congrArg (fun z : ℤ => z*y) huv
  have hq := mul_pos (show 0 < u-1 by omega) hy
  have hineq : u*((u-1)*y-v*x) < 0 := by nlinarith only [hm, he, hq]
  have hneg := neg_of_mul_neg_right hineq hu0.le
  linarith

/-- Every positive solution reaches a seed by strict descent on the second coordinate. -/
theorem orbit_complete {k u v : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (huv : u^2-k*v^2 = 1) (z : Point) (hx : 0 < z.1) (hy : 0 < z.2)
    (hn : Norm k z = 4-k) :
    ∃ seed, Seed k u v seed ∧ ∃ j : ℕ, j < z.2.toNat ∧ (Advance k u v)^[j] seed = z := by
  generalize he : z.2.toNat = n
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hs : (Retreat k u v z).1 ≤ 0
    · refine ⟨z, ⟨hx,hy,hn,hs⟩, 0, ?_, rfl⟩
      omega
    · rcases z with ⟨x,y⟩
      change y.toNat = n at he
      change 0 < y at hy
      have hy' := retreat_positive_y hk hu hv hx hy hn huv
      have hs' : 0 < (Retreat k u v (x,y)).1 := lt_of_not_ge hs
      have hlt := retreat_y_lt hu hv hy hs' huv
      change (Retreat k u v (x,y)).2 < y at hlt
      have hnorm := (norm_retreat (x,y) huv).trans hn
      have hsmall : (Retreat k u v (x,y)).2.toNat < n := by omega
      obtain ⟨w,hseed,j,hj,hiter⟩ := ih _ hsmall _ hs' hy' hnorm rfl
      refine ⟨w,hseed,j+1,by omega,?_⟩
      rw [Function.iterate_succ_apply', hiter, advance_retreat _ huv]

/-- Upper bounds for the finite initial seed rectangle. -/
theorem seed_box {k u v : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (huv : u^2-k*v^2 = 1) {x y : ℤ} (seed : Seed k u v (x,y)) :
    y < u ∧ x < k*u := by
  obtain ⟨hx,hy,hn,hs⟩ := seed
  have hs' : u*x ≤ k*v*y := sub_nonpos.mp hs
  dsimp [Norm] at hn
  have hk0 : 0 < k := by omega
  have hu0 : 0 < u := by omega
  have hs2 : (u*x)^2 ≤ (k*v*y)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ k*v*y+u*x by positivity)]
  have hs3 : x^2 ≤ k*v^2*(k-4) := by
    nlinarith only [hs2, congrArg (fun w : ℤ => w*x^2) huv,
      congrArg (fun w : ℤ => w*(k*v^2)) hn]
  have hbig : k*y^2 ≤ u^2*(k-4) := by
    nlinarith only [hs3, hn, congrArg (fun w : ℤ => w*(k-4)) huv]
  have hyu : y < u := by
    by_contra! h
    have hm : 0 ≤ (y-u)*(y+u)*k := by positivity
    have hp : 0 < 4*u^2 := by positivity
    nlinarith only [hm,hbig,hp]
  refine ⟨hyu, ?_⟩
  by_contra! h
  have hm : 0 ≤ (x-k*u)*(x+k*u) := by positivity
  have hk1 : 0 < k-1 := by omega
  have hlarge : 0 < (k-1)*k*u^2 := by positivity
  have hgap : 0 ≤ u^2*(k-4) := by positivity
  nlinarith only [hm,hbig,hn,hlarge,hgap,
    (show 0 < 4*u^2 by positivity), (show 0 < k-4 by omega)]

#print axioms norm_advance
#print axioms norm_ordowski_iff
#print axioms orbit_complete
#print axioms seed_box

def Candidate (k : ℤ) (y : ℕ) : Point :=
  (↑(Nat.sqrt (k*(y:ℤ)^2+4-k).toNat), y)

def SeedTest (k u v : ℤ) (z : Point) : Bool :=
  decide (0 < z.1 ∧ 0 < z.2 ∧ Norm k z = 4-k ∧ (Retreat k u v z).1 ≤ 0)

def SeedScan (k u v : ℤ) : List Point :=
  ((List.range u.toNat).map (Candidate k)).filter (SeedTest k u v)

/-- Compare the proposed seed set with the kernel-computed finite scan. -/
def CheckSeeds (k u v : ℤ) (proposed : List Point) : Bool :=
  (SeedScan k u v).all proposed.contains && proposed.all (SeedTest k u v)

theorem mem_seed_scan {k u v : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (huv : u^2-k*v^2=1) {z : Point} (hz : Seed k u v z) :
    z ∈ SeedScan k u v := by
  rcases z with ⟨x,y⟩
  obtain ⟨hlt,_⟩ := seed_box hk hu hv huv hz
  have hseed := hz
  obtain ⟨hx,hy,hn,hs⟩ := hz
  change 0 < x at hx
  change 0 < y at hy
  dsimp [Norm] at hn
  have hyu : y.toNat < u.toNat := by omega
  have hycast : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy.le
  have hxcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hcast : (k*y^2+4-k).toNat = x.toNat^2 := by
    have he : k*y^2+4-k = (x.toNat:ℤ)^2 := by rw [hxcast]; linarith
    rw [he]
    norm_cast
  have hpoint : Candidate k y.toNat = (x,y) := by
    simp [Candidate, hycast, hcast, Nat.sqrt_eq', hxcast]
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨y.toNat,List.mem_range.mpr hyu,hpoint⟩,?_⟩
  exact decide_eq_true hseed

theorem checked_seed_coverage {k u v : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (huv : u^2-k*v^2=1) {proposed : List Point} (check : CheckSeeds k u v proposed = true)
    {z : Point} (hz : Seed k u v z) : z ∈ proposed := by
  simp [CheckSeeds, List.all_eq_true] at check
  exact check.1 z.1 z.2 (mem_seed_scan hk hu hv huv hz)

theorem iterate_growth {k u v : ℤ} (hk : 0 < k) (hu : 1 < u) (hv : 0 < v)
    (z : Point) (hx : 0 < z.1) (hy : 0 < z.2) (j : ℕ) :
    0 < ((Advance k u v)^[j] z).1 ∧ u^j ≤ ((Advance k u v)^[j] z).2 := by
  have hu0 : 0 < u := by omega
  induction j with
  | zero => simpa using And.intro hx (show 1 ≤ z.2 by omega)
  | succ j ih =>
    generalize he : (Advance k u v)^[j] z = w at ih ⊢
    rw [Function.iterate_succ_apply', he]
    have hwx : 0 < w.1 := ih.1
    have hw : 0 < w.2 := lt_of_lt_of_le (by positivity) ih.2
    refine ⟨by dsimp [Advance]; positivity, ?_⟩
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih.2 hu0.le).trans (by dsimp [Advance]; linarith [mul_nonneg hv.le ih.1.le])

def OrbitPoints (f : Point → Point) (z : Point) : ℕ → List Point
  | 0 => []
  | j+1 => z :: OrbitPoints f (f z) j

theorem mem_orbit_points (f : Point → Point) (z : Point) {j fuel : ℕ} (h : j < fuel) :
    f^[j] z ∈ OrbitPoints f z fuel := by
  induction fuel generalizing j z with
  | zero => omega
  | succ fuel ih =>
    cases j with
    | zero => simp [OrbitPoints]
    | succ j =>
      rw [Function.iterate_succ_apply, OrbitPoints]
      exact List.mem_cons_of_mem _ (ih _ (by omega))

def ScanShard (k u v : ℤ) (proposed : List Point) (fuel : ℕ) (lo hi : ℤ) : List Point :=
  (proposed.flatMap fun z => OrbitPoints (Advance k u v) z fuel).filter
    (fun z => decide (lo ≤ z.2 ∧ z.2 < hi))

theorem orbit_points_sound {k u v : ℤ} (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (huv : u^2-k*v^2=1) {seed z : Point} {fuel : ℕ} (hx : 0 < seed.1)
    (hy : 0 < seed.2) (hn : Norm k seed = 4-k)
    (hz : z ∈ OrbitPoints (Advance k u v) seed fuel) :
    0 < z.1 ∧ 0 < z.2 ∧ Norm k z = 4-k := by
  induction fuel generalizing seed with
  | zero => simp [OrbitPoints] at hz
  | succ fuel ih =>
    rw [OrbitPoints, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨hx,hy,hn⟩
    · exact ih (by dsimp [Advance]; positivity) (by dsimp [Advance]; positivity)
        ((norm_advance seed huv).trans hn) hz

theorem shard_sound_of_seeds {k u v lo hi : ℤ} (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (huv : u^2-k*v^2=1) {proposed : List Point} (seeds_sound : ∀ seed ∈ proposed, Seed k u v seed)
    {fuel : ℕ} {z : Point} (hz : z ∈ ScanShard k u v proposed fuel lo hi) :
    0 < z.1 ∧ 0 < z.2 ∧ Norm k z = 4-k ∧ lo ≤ z.2 ∧ z.2 < hi := by
  obtain ⟨hscan, hbox⟩ := List.mem_filter.mp hz
  obtain ⟨seed, hs, hrep⟩ := List.mem_flatMap.mp hscan
  have hseed := seeds_sound seed hs
  obtain ⟨hx,hy,hn⟩ := orbit_points_sound hk hu hv huv hseed.1 hseed.2.1 hseed.2.2.1 hrep
  exact ⟨hx,hy,hn, of_decide_eq_true hbox⟩

theorem shard_sound {k u v lo hi : ℤ} (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (huv : u^2-k*v^2=1) {proposed : List Point} (hc : CheckSeeds k u v proposed = true)
    {fuel : ℕ} {z : Point} (hz : z ∈ ScanShard k u v proposed fuel lo hi) :
    0 < z.1 ∧ 0 < z.2 ∧ Norm k z = 4-k ∧ lo ≤ z.2 ∧ z.2 < hi := by
  apply shard_sound_of_seeds hk hu hv huv ?_ hz
  intro seed hs
  unfold Seed
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 seed hs)

/-- A certified domain covers all positive norm points in the half-open height shard. -/
theorem shard_complete_of_seeds {k u v lo hi : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (huv : u^2-k*v^2 = 1) {proposed : List Point} (seeds_complete : ∀ seed, Seed k u v seed → seed ∈ proposed)
    {fuel : ℕ} (hcap : hi ≤ u^fuel) (z : Point) (hx : 0 < z.1) (hy : 0 < z.2)
    (hn : Norm k z = 4-k) (hlo : lo ≤ z.2) (hhi : z.2 < hi) :
    z ∈ ScanShard k u v proposed fuel lo hi := by
  obtain ⟨seed, hs, j, _, hj⟩ := orbit_complete hk hu hv huv z hx hy hn
  have hsMem := seeds_complete seed hs
  have hpow := (iterate_growth (show 0 < k by omega) hu hv seed hs.1 hs.2.1 j).2
  rw [hj] at hpow
  have jlt : j < fuel := by
    by_contra! h
    have hmono : u^fuel ≤ u^j := pow_le_pow_right₀ (by omega) h
    omega
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨seed, hsMem, ?_⟩, decide_eq_true ⟨hlo,hhi⟩⟩
  rw [← hj]
  exact mem_orbit_points _ _ jlt

theorem shard_complete {k u v lo hi : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (huv : u^2-k*v^2 = 1) {proposed : List Point} (hc : CheckSeeds k u v proposed = true)
    {fuel : ℕ} (hcap : hi ≤ u^fuel) (z : Point) (hx : 0 < z.1) (hy : 0 < z.2)
    (hn : Norm k z = 4-k) (hlo : lo ≤ z.2) (hhi : z.2 < hi) :
    z ∈ ScanShard k u v proposed fuel lo hi :=
  shard_complete_of_seeds hk hu hv huv (fun _ hs => checked_seed_coverage hk hu hv huv hc hs)
    hcap z hx hy hn hlo hhi

/-- An external exclusion test contributes only via a kernel-reduced Boolean scan. -/
theorem checked_shard_exclusion {k u v lo hi : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (huv : u^2-k*v^2 = 1) {proposed : List Point} (hc : CheckSeeds k u v proposed = true)
    {fuel : ℕ} (hcap : hi ≤ u^fuel) (keep : Point → Bool)
    (empty : (ScanShard k u v proposed fuel lo hi).all (fun z => !keep z) = true)
    (z : Point) (hx : 0 < z.1) (hy : 0 < z.2) (hn : Norm k z = 4-k)
    (hlo : lo ≤ z.2) (hhi : z.2 < hi) : keep z = false := by
  have h := List.all_eq_true.mp empty z (shard_complete hk hu hv huv hc hcap z hx hy hn hlo hhi)
  simpa using h

#print axioms mem_seed_scan
#print axioms checked_seed_coverage
#print axioms shard_complete
#print axioms shard_sound
#print axioms checked_shard_exclusion

/-- The same checked seed certificate is reusable across disjoint height shards. -/
def fiveSeeds : List Point := [(2,1)]

theorem five_seed_check : CheckSeeds 5 9 4 fiveSeeds = true := by decide +kernel

theorem five_first_points : ScanShard 5 9 4 fiveSeeds 3 2 305 = [(38,17)] := by decide

theorem five_second_points : ScanShard 5 9 4 fiveSeeds 4 305 5474 = [(682,305),(12238,5473)] := by decide

theorem five_checked_shard {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hn : x^2-5*y^2 = -1)
    (hlo : 2 ≤ y) (hhi : y < 305) : x % 10 ≠ 0 := by
  have h := checked_shard_exclusion (k := 5) (u := 9) (v := 4)
    (by decide) (by decide) (by decide) (by decide) five_seed_check (fuel := 3)
    (lo := 2) (hi := 305) (by decide) (fun a => decide (a.1 % 10 = 0))
    (by decide) (x,y) hx hy (by simpa [Norm] using hn) hlo hhi
  simpa using h

#print axioms five_checked_shard

end Ordowski224.PellCertificate
