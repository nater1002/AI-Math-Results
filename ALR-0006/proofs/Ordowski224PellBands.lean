import Ordowski224Pell
import Ordowski224PellCertificate

set_option autoImplicit false

namespace Ordowski224.PellCertificate

/-- Two unimodular columns and a certified coefficient limit for [q, hi). -/
structure Band where
  p : ℤ
  q : ℤ
  prevP : ℤ
  prevQ : ℤ
  hi : ℤ
  radius : ℕ
deriving Repr

def Band.D (b : Band) (k : ℤ) : ℤ := b.p^2-k*b.q^2

def Band.E (b : Band) (k : ℤ) : ℤ := b.p*b.prevP-k*b.q*b.prevQ

def Band.Valid (b : Band) (k : ℤ) : Prop :=
  0 < b.p ∧ 0 < b.q ∧ b.q < b.hi ∧ (b.p*b.prevQ-b.q*b.prevP)^2 = 1 ∧
  b.D k ≠ 0 ∧ |b.D k| *(b.hi-1)+(k-4)*b.q < b.p*((b.radius:ℤ)+1)

def Band.check (b : Band) (k : ℤ) : Bool :=
  decide (0 < b.p ∧ 0 < b.q ∧ b.q < b.hi ∧ (b.p*b.prevQ-b.q*b.prevP)^2 = 1 ∧
  b.D k ≠ 0 ∧ |b.D k| *(b.hi-1)+(k-4)*b.q < b.p*((b.radius:ℤ)+1))

def Band.point (b : Band) (k c w : ℤ) : Point :=
  let a := (w-c*b.E k) / b.D k
  (a*b.p+c*b.prevP, a*b.q+c*b.prevQ)

def Band.candidates (b : Band) (k : ℤ) : List Point :=
  (List.range (2*b.radius+1)).flatMap fun (j : ℕ) =>
    let c : ℤ := (j:ℤ)-b.radius
    let r : ℤ := Nat.sqrt (k*c^2+b.D k*(4-k)).toNat
    [b.point k c r, b.point k c (-r)]

/-- Recover a positive norm point by checking the two square-root signs. -/
theorem band_complete {k : ℤ} (hk : 4 ≤ k) {b : Band} (hb : b.Valid k)
    {x y : ℤ} (hx : 0 < x) (hlo : b.q ≤ y) (hhi : y < b.hi)
    (hn : Norm k (x,y) = 4-k) : (x,y) ∈ b.candidates k := by
  obtain ⟨hp,hq,_,hdet,hD,hcap⟩ := hb
  change x^2-k*y^2 = 4-k at hn
  obtain ⟨a,c,heX,heY,habs⟩ := integral_band_coordinates (x := x) (y := y) hdet
  have hbound := pell_band_bound hp hq hx hlo (show y ≤ b.hi-1 by omega) hk hn
  have hclt : |c| < (b.radius : ℤ)+1 := by
    have hm : |c| *b.p ≤ |b.D k| *(b.hi-1)+(k-4)*b.q := by
      simpa only [habs, Band.D] using hbound
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right h hp.le
    nlinarith only [hm, hcap, hmul]
  have hc0 : 0 ≤ c+(b.radius:ℤ) := by
    have h := neg_abs_le c
    omega
  have hcast : ((c+(b.radius:ℤ)).toNat:ℤ) = c+b.radius := Int.toNat_of_nonneg hc0
  have hindex : (c+(b.radius:ℤ)).toNat < 2*b.radius+1 := by
    have h := le_abs_self c
    omega
  let w := a*b.D k+c*b.E k
  have hw : w^2 = k*c^2+b.D k*(4-k) := by
    have hh := pell_band_discriminant hdet (by rw [← heX, ← heY]; exact hn)
    simpa [w, Band.D, Band.E, mul_comm] using hh
  have habs0 : 0 ≤ |w| := abs_nonneg _
  have hNat : (k*c^2+b.D k*(4-k)).toNat = (|w|.toNat)^2 := by
    have he : k*c^2+b.D k*(4-k) = (|w|.toNat:ℤ)^2 := by
      rw [Int.toNat_of_nonneg habs0]
      simpa [sq_abs] using hw.symm
    rw [he]
    norm_cast
  have hroot : (Nat.sqrt (k*c^2+b.D k*(4-k)).toNat:ℤ) = |w| := by
    rw [hNat, Nat.sqrt_eq', Int.toNat_of_nonneg habs0]
  have hpoint : b.point k c w = (x,y) := by
    have hd : w-c*b.E k = a*b.D k := by dsimp [w]; ring
    simp [Band.point, hd, Int.mul_ediv_cancel _ hD, heX, heY]
  apply List.mem_flatMap.mpr
  refine ⟨(c+(b.radius:ℤ)).toNat, List.mem_range.mpr hindex, ?_⟩
  have hj : ((c+(b.radius:ℤ)).toNat:ℤ)-b.radius = c := by rw [hcast]; ring
  simp only [hj, hroot]
  by_cases hwpos : 0 ≤ w
  · rw [abs_of_nonneg hwpos, ← hpoint]
    simp
  · have hsign : -|w| = w := by rw [abs_of_neg (lt_of_not_ge hwpos), neg_neg]
    rw [hsign, ← hpoint]
    simp

def CheckChain (k finish : ℤ) (start : ℤ) : List Band → Bool
  | [] => decide (start = finish)
  | b::bs => (decide (b.q = start ∧ b.hi ≤ finish) && b.check k) &&
      CheckChain k finish b.hi bs

theorem chain_covers {k finish start y : ℤ} {bands : List Band}
    (hc : CheckChain k finish start bands = true) (hlo : start ≤ y) (hhi : y < finish) :
    ∃ b ∈ bands, b.Valid k ∧ b.q ≤ y ∧ y < b.hi := by
  induction bands generalizing start with
  | nil =>
    have h : start = finish := of_decide_eq_true hc
    omega
  | cons b bs ih =>
    have hc' := Bool.and_eq_true_iff.mp hc
    have info := Bool.and_eq_true_iff.mp hc'.1
    have hb : b.q = start ∧ b.hi ≤ finish := of_decide_eq_true info.1
    by_cases hy : y < b.hi
    · refine ⟨b, by simp, ?_, by omega, hy⟩
      unfold Band.Valid
      exact of_decide_eq_true info.2
    · obtain ⟨c,hm,hvalid,hlo',hhi'⟩ := ih hc'.2 (by omega)
      exact ⟨c, List.mem_cons_of_mem _ hm, hvalid, hlo', hhi'⟩

def CheckBandSeeds (k u v : ℤ) (bands : List Band) (proposed : List Point) : Bool :=
  CheckChain k u 1 bands &&
    (bands.all fun b => (b.candidates k).all fun z =>
      !SeedTest k u v z || proposed.contains z) &&
    proposed.all (SeedTest k u v)

theorem checked_band_seed_coverage {k u v : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (huv : u^2-k*v^2=1) {bands : List Band} {proposed : List Point}
    (hc : CheckBandSeeds k u v bands proposed = true) {z : Point} (hz : Seed k u v z) :
    z ∈ proposed := by
  have hc' := (Bool.and_eq_true_iff.mp hc).1
  have hc'' := Bool.and_eq_true_iff.mp hc'
  rcases z with ⟨x,y⟩
  have hy := (seed_box hk hu hv huv hz).1
  obtain ⟨b,hmem,hvalid,hlo,hhi⟩ :=
    chain_covers hc''.1 (show 1 ≤ y from hz.2.1) hy
  have hcan := band_complete (show 4 ≤ k by omega) hvalid hz.1 hlo hhi hz.2.2.1
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc''.2 b hmem) (x,y) hcan
  have hseed : SeedTest k u v (x,y) = true := decide_eq_true hz
  simpa [hseed] using h

#print axioms band_complete
#print axioms chain_covers
#print axioms checked_band_seed_coverage

/-- A successful band certificate proves the exact solution set of the orbit scan. -/
theorem checked_band_shard_iff {k u v lo hi : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (huv : u^2-k*v^2=1) {bands : List Band} {proposed : List Point}
    (hc : CheckBandSeeds k u v bands proposed = true) {fuel : ℕ} (hcap : hi ≤ u^fuel)
    (z : Point) :
    z ∈ ScanShard k u v proposed fuel lo hi ↔
      0 < z.1 ∧ 0 < z.2 ∧ Norm k z = 4-k ∧ lo ≤ z.2 ∧ z.2 < hi := by
  constructor
  · intro hz
    refine shard_sound_of_seeds (by omega) (by omega) hv huv ?_ hz
    intro seed hs
    unfold Seed
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 seed hs)
  · rintro ⟨hx,hy,hn,hlo,hhi⟩
    exact shard_complete_of_seeds hk hu hv huv
      (fun _ hs => checked_band_seed_coverage hk hu hv huv hc hs) hcap z hx hy hn hlo hhi

#print axioms checked_band_shard_iff


/-- Bounds from a separate mathematical reduction, independently consumed by the sieve. -/
structure Prefix where
  p : ℕ
  q : ℕ
  cap : ℕ
deriving Repr

def PrefixBase (row : Prefix) (x : ℤ) : Prop :=
  2*(row.p:ℤ)^2 ∣ x ∧ 2*(row.q:ℤ) ∣ x ∧ ¬ (2*(row.q:ℤ)^2 ∣ x)

def ThirdSquare (row : Prefix) (x : ℤ) (r : ℕ) : Prop :=
  row.q < r ∧ r%2 = 1 ∧ r.Coprime (row.p*row.q) ∧ 2*(r:ℤ)^2 ∣ x

def Prefix.hit (row : Prefix) (x : ℤ) : Bool :=
  decide (2*(row.p:ℤ)^2 ∣ x ∧ 2*(row.q:ℤ) ∣ x ∧ ¬ (2*(row.q:ℤ)^2 ∣ x)) &&
    (List.range (row.cap+1-row.q)).any fun j =>
      let r := row.q+j
      decide (row.q < r ∧ r%2 = 1 ∧ r.Coprime (row.p*row.q) ∧ 2*(r:ℤ)^2 ∣ x)

theorem prefix_hit_of_third {row : Prefix} {x : ℤ} {r : ℕ} (hb : PrefixBase row x)
    (hr : ThirdSquare row x r) (hcap : r ≤ row.cap) : row.hit x = true := by
  unfold Prefix.hit
  have hqr := hr.1
  have hsum : row.q+(r-row.q) = r := by omega
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hb, List.any_eq_true.mpr ?_⟩
  refine ⟨r-row.q, List.mem_range.mpr (by omega), ?_⟩
  simp only [hsum]
  exact decide_eq_true hr

def CheckPrefixExclusion (prefixes : List Prefix) (points : List Point) : Bool :=
  points.all fun z => prefixes.all fun b => !b.hit z.1

theorem checked_no_third {prefixes : List Prefix} {points : List Point}
    (hc : CheckPrefixExclusion prefixes points = true) {z : Point} (hz : z ∈ points)
    {row : Prefix} (hb : row ∈ prefixes) {r : ℕ} (hcap : r ≤ row.cap)
    (hbase : PrefixBase row z.1) (hr : ThirdSquare row z.1 r) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc z hz) row hb
  simp [prefix_hit_of_third hbase hr hcap] at h

#print axioms checked_no_third


/-- Check adjacent keys after a bounded stable radix pass. -/
def StrictKeys : List ℕ → Bool
  | x::y::rest => decide (x < y) && StrictKeys (y::rest)
  | _ => true

private theorem strict_keys_pairwise : ∀ keys : List ℕ, StrictKeys keys = true →
    keys.Pairwise (· < ·)
  | [], _ => .nil
  | [x], _ => .cons (by simp) .nil
  | x::y::rest, h => by
    have hh := Bool.and_eq_true_iff.mp h
    have hxy : x < y := of_decide_eq_true hh.1
    have htail := strict_keys_pairwise (y::rest) hh.2
    refine .cons (fun z hz => ?_) htail
    rcases List.mem_cons.mp hz with he | hm
    · subst z
      exact hxy
    · exact hxy.trans ((List.pairwise_cons.mp htail).1 z hm)

private theorem partition_perm (f : ℕ → Bool) (xs : List ℕ) :
    ((xs.filter f) ++ (xs.filter fun x => !f x)).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x
    · simpa [List.filter_cons, h] using List.perm_middle.trans (ih.cons x)
    · simpa [List.filter_cons, h] using ih.cons x

def RadixKeys (keys : List ℕ) (bit : ℕ) : ℕ → List ℕ
  | 0 => keys
  | fuel+1 => RadixKeys ((keys.filter fun x => !x.testBit bit) ++
      keys.filter (fun x => x.testBit bit)) (bit+1) fuel

private theorem radix_perm (keys : List ℕ) (bit fuel : ℕ) :
    (RadixKeys keys bit fuel).Perm keys := by
  induction fuel generalizing keys bit with
  | zero => simp [RadixKeys]
  | succ fuel ih =>
    unfold RadixKeys
    exact (ih _ _).trans (by simpa using partition_perm (fun x => !x.testBit bit) keys)

def PointKey (modulus : ℕ) (z : Point) : ℕ := (z.1 % (modulus:ℤ)).toNat

def CheckDistinct (modulus width : ℕ) (points : List Point) : Bool :=
  StrictKeys (RadixKeys (points.map (PointKey modulus)) 0 width)

/-- Any modulus and digit budget are safe when the certificate accepts. -/
theorem checked_distinct {modulus width : ℕ} {points : List Point}
    (hc : CheckDistinct modulus width points = true) : points.Nodup := by
  have hs := strict_keys_pairwise _ hc
  have hd : (RadixKeys (points.map (PointKey modulus)) 0 width).Nodup :=
    hs.imp (fun h he => by subst_vars; exact lt_irrefl _ h)
  have hm := (radix_perm (points.map (PointKey modulus)) 0 width).nodup_iff.mp hd
  exact hm.of_map _

#print axioms checked_distinct

private def smallBands : List Band := [⟨2,1,1,0,4,2⟩, ⟨9,4,2,1,9,1⟩]

example : CheckBandSeeds 5 9 4 smallBands [(2,1)] = true := by decide +kernel
example : CheckBandSeeds 5 9 4 smallBands [] = false := by decide +kernel
example : CheckBandSeeds 5 9 4 [⟨2,1,1,0,4,1⟩, ⟨9,4,2,1,9,1⟩] [(2,1)] = false := by
  decide +kernel
example : CheckBandSeeds 5 9 4 [⟨2,1,1,0,3,2⟩, ⟨9,4,2,1,9,1⟩] [(2,1)] = false := by
  decide +kernel

end Ordowski224.PellCertificate
