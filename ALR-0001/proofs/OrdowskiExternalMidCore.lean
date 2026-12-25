import OrdowskiExternalBase
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Push

/-!
Apache-2.0 derivative of @ECqwq's contribution to Left to Solve (PR #260195),
commit 0c606ac9c28b6e706f32fa67749dfba28b5ea0ab, original SHA-256
db5c5e6c3639551af45990bb558160a648359368804fa6a099138a2f0df072a0.
Changes by AI-Math-Lab: local count-equivalence and ancestor interface imports,
namespace isolation, removal of the unused small-prime premise from the final
theorem. Core scale reduction and exhaustive Pell orbit certificates are
the cited upstream author's work. See corresponding attribution and license.
-/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid

/-!
Ordowski's square-count conjecture, four distinct odd prime factors and quotient
16 < k < 256, with unrestricted positive exponents. Credit: @ECqwq, with Codex.
Thomas Ordowski posed the conjecture (OEIS A000224). The local count and CRT
identities are imported from @HudZah's earlier reductions. The use of prime and
prime-power scales is related to @MrSeizy's general finiteness bound (#9720),
and the four-prime Pell normalization was previously given in #121117.
Source: https://github.com/lefttosolve2/open-math-agents/pull/9720
Source: https://github.com/lefttosolve2/open-math-agents/pull/121117

An exponent-one prime needs only one approximation scale. If c of the four
exponents are one and all those primes are at least B, then
256 B^(2c) < k (B+1)^(2c). This bounds both the size of a simple prime and
the number of scales. Integer separation bounds each successive scale by a
constant times the square of the preceding product. A checked table gives an
effective bit bound for each k. A Pell unit, seed descent, and determinant
bounds certify complete orbit coverage. Prime-power counts and the remaining
large-prime ratios eliminate the points at four successive prime cutoffs.
-/

/-! Isolation of the prime-base and prime-power scales in the local square count. -/
namespace OrdowskiScales

structure Component where
  p : ℕ
  u : ℕ
  c : ℕ
  base : 3≤p
  power : p≤u
  small : c≤2*p+1

def Component.ratio (v : Component) : ℚ :=
  (v.p*v.u+v.c : ℕ)/(((v.p+1)*v.u : ℕ) : ℚ)

def Component.num (v : Component) (x : ℕ) : ℕ :=
  if v.u<x then v.p*v.u+v.c else if v.p<x then v.p else 1

def Component.den (v : Component) (x : ℕ) : ℕ :=
  if v.u<x then (v.p+1)*v.u else if v.p<x then v.p+1 else 1

def Component.approx (v : Component) (x : ℕ) : ℚ := (v.num x : ℚ)/(v.den x : ℚ)

def known (x t : ℕ) : ℕ := if t<x then t else 1

theorem Component.den_bound (v : Component) (x : ℕ) :
    0<v.den x ∧ v.den x≤2*(known x v.p * known x v.u) := by
  have hp := v.base
  have hp' := v.power
  unfold Component.den known
  by_cases h : v.u<x
  · simp only [ite_eq_left h,ite_eq_left (show v.p<x by omega)]
    exact ⟨Nat.mul_pos (Nat.succ_pos _) (show 0<v.u by omega),
      by nlinarith only [Nat.mul_le_mul_right v.u (show v.p+1≤2*v.p by omega)]⟩
  · by_cases g : v.p<x <;> simp [h,g] <;> omega

theorem Component.estimates (v : Component) (x : ℕ) (xp : 0<x) :
    0≤v.ratio ∧ v.ratio≤2 ∧ 0≤v.approx x ∧ v.approx x≤2 ∧
    (x:ℚ)*|v.ratio-v.approx x|≤2 := by
  obtain ⟨p,u,c,hp,hu,hc⟩ := v
  have pp : 3≤(p:ℚ) := by exact_mod_cast hp
  have pu : (p:ℚ)≤u := by exact_mod_cast hu
  have cc : (c:ℚ)≤2*p+1 := by exact_mod_cast hc
  have cp : 0≤(c:ℚ) := by positivity
  have xx : 0<(x:ℚ) := by positivity
  have uu : 0<(u:ℚ) := by linarith
  have pd : 0<(p:ℚ)+1 := by linarith
  let R := ((p:ℚ)*u+c)/(((p:ℚ)+1)*u)
  have exactR : 0≤R ∧ R≤2 := by
    dsimp [R]
    constructor
    · positivity
    · apply (div_le_iff₀ (mul_pos pd uu)).mpr
      nlinarith only [cc,mul_nonneg (show 0≤(p:ℚ)-1 by linarith) (show 0≤(u:ℚ)-2 by linarith),pu,pp]
  simp only [Component.ratio,Component.approx,Component.num,Component.den,Nat.cast_add,
    Nat.cast_mul,Nat.cast_one]
  refine ⟨exactR.1,exactR.2,?_⟩
  by_cases us : u<x
  · simpa [us] using (show 0≤R ∧ R≤2 ∧ (0:ℚ)≤2 from ⟨exactR.1,exactR.2,by norm_num⟩)
  simp only [ite_eq_right us]
  have xu : (x:ℚ)≤u := by exact_mod_cast (show x≤u by omega)
  by_cases ps : p<x
  · simp only [ite_eq_left ps,Nat.cast_add,Nat.cast_one]
    have delta : R-(p:ℚ)/(p+1)=c/(((p:ℚ)+1)*u) := by
      dsimp [R]
      field_simp
      <;> ring
    change 0≤(p:ℚ)/(p+1) ∧ (p:ℚ)/(p+1)≤2 ∧ (x:ℚ)*|R-(p:ℚ)/(p+1)|≤2
    refine ⟨by positivity,(div_le_iff₀ pd).mpr (by linarith),?_⟩
    rw [delta,abs_of_nonneg (by positivity),mul_div_assoc',div_le_iff₀ (mul_pos pd uu)]
    nlinarith only [mul_le_mul xu cc cp uu.le,uu.le]
  · simp only [ite_eq_right ps,Nat.cast_one,div_one]
    refine ⟨by norm_num,by norm_num,?_⟩
    have px : (x:ℚ)≤p := by exact_mod_cast (show x≤p by omega)
    have delta : R-1=((c:ℚ)-u)/(((p:ℚ)+1)*u) := by
      dsimp [R]
      field_simp
      <;> ring
    change (x:ℚ)*|R-1|≤2
    rw [delta,abs_div,abs_of_pos (mul_pos pd uu),mul_div_assoc',div_le_iff₀ (mul_pos pd uu)]
    rcases le_total (u:ℚ) c with le|le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)]
      nlinarith only [mul_le_mul xu cc cp uu.le,mul_nonneg xx.le uu.le,uu.le]
    · rw [abs_of_nonpos (sub_nonpos.mpr le)]
      nlinarith only [mul_le_mul_of_nonneg_right px uu.le,mul_nonneg xx.le cp,uu.le,
        mul_nonneg (show 0≤(p:ℚ) by positivity) uu.le]

end OrdowskiScales

open OeisA224
namespace OrdowskiThree
open OrdowskiScales

def correction (p e : ℕ) : ℕ := if Even e then p+2 else 2*p+1

def localNum (p e : ℕ) : ℕ := p*p^e+correction p e

def component (p e : ℕ) (hp : 3≤p) (he : 0<e) : Component :=
  ⟨p,p^e,correction p e,hp,Nat.le_pow he,by unfold correction; split <;> omega⟩

theorem local_count {p e : ℕ} (hp : p.Prime) (odd : 3≤p) :
    2*(p+1)*a (p^e) = localNum p e :=
  OMA.RoughSquares.cleared _ _ hp (hp.odd_of_ne_two (by omega))

theorem count_pos {p e : ℕ} (hp : p.Prime) (odd : 3≤p) : 0<a (p^e) := by
  have h := local_count (e:=e) hp odd
  have pp := Nat.mul_pos hp.pos (pow_pos hp.pos e)
  unfold localNum at h
  by_contra! bad
  rw [show a (p^e)=0 by omega,mul_zero] at h
  omega

theorem ratio_count {p e : ℕ} (hp : p.Prime) (odd : 3≤p) (he : 0<e) :
    (component p e odd he).ratio*(p^e:ℕ) = 2*(a (p^e):ℚ) := by
  have h : 2*((p:ℚ)+1)*a (p^e)=localNum p e := by exact_mod_cast local_count hp odd
  change ((localNum p e:ℕ):ℚ)/(((p+1)*p^e:ℕ):ℚ)*(p^e:ℕ)=_
  push_cast at *
  rw [←h]
  have hu : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  field_simp
end OrdowskiThree

namespace OrdowskiThree
open OeisA224

structure PrimePower where
  p : ℕ
  e : ℕ
  prime : p.Prime
  lower : 3≤p
  ep : 0<e

def PrimePower.value (v : PrimePower) := v.p^v.e
def PrimePower.count (v : PrimePower) := a v.value

theorem PrimePower.pos (v : PrimePower) : 0<v.value := pow_pos v.prime.pos _
theorem PrimePower.nonempty (v : PrimePower) : 0<v.count := count_pos v.prime v.lower

theorem PrimePower.eqn (v : PrimePower) :
    2*(v.p+1)*v.count = v.p*v.value+correction v.p v.e := local_count v.prime v.lower

theorem PrimePower.value_ge (v : PrimePower) : v.p≤v.value := Nat.le_pow v.ep

theorem PrimePower.ratio_bounds (v : PrimePower) {B : ℕ} (lo : B≤v.p) :
    B*v.value ≤ 2*(B+1)*v.count ∧ 2*B*v.count ≤ (B+1)*v.value := by
  have hv := v.value_ge
  have e := v.eqn
  have pos := v.lower
  have cor : correction v.p v.e≤2*v.p+1 := by unfold correction; split <;> omega
  constructor
  · apply Nat.le_of_mul_le_mul_left (c:=v.p+1) _ (by omega)
    nlinarith only [Nat.mul_le_mul_right v.value lo,
      congrArg (fun x => (B+1)*x) e,Nat.zero_le ((B+1)*correction v.p v.e)]
  · apply Nat.le_of_mul_le_mul_left (c:=v.p+1) _ (by omega)
    nlinarith only [Nat.mul_le_mul_left B cor,Nat.mul_le_mul_left B hv,
      Nat.mul_le_mul_right (v.p+1) (lo.trans hv),congrArg (fun x => B*x) e]

theorem PrimePower.repeat_upper (v : PrimePower) (rep : v.e≠1) : 2*v.count≤v.value := by
  have two : 2≤v.e := by have := v.ep; omega
  have sq := Nat.pow_le_pow_right v.prime.pos two
  change v.p^2≤v.value at sq
  have lower := v.lower
  have cor : correction v.p v.e≤2*v.p+1 := by unfold correction; split <;> omega
  apply Nat.le_of_mul_le_mul_left (c:=v.p+1) _ (by omega)
  nlinarith only [v.eqn,sq,cor,Nat.mul_self_le_mul_self (show 3≤v.p by omega),
    Nat.zero_le ((v.p-3)*(v.p-3)),show 2*v.p+1≤v.p^2 by
      nlinarith only [Nat.mul_le_mul_right v.p lower,lower]]

def productN (l : List PrimePower) := (l.map PrimePower.value).prod
def productA (l : List PrimePower) := (l.map PrimePower.count).prod

theorem list_bounds (l : List PrimePower) {B : ℕ} (lo : ∀ v∈l, B≤v.p) :
    B^l.length*productN l ≤ 2^l.length*productA l*(B+1)^l.length ∧
    2^l.length*productA l*B^l.length ≤ productN l*(B+1)^l.length ∧
    B^l.length ≤ productN l := by
  induction l with
  | nil => simp [productN,productA]
  | cons v l ih =>
    have b := lo v (by simp)
    obtain ⟨one,two,low⟩ := ih (fun x h => lo x (by simp [h]))
    obtain ⟨low1,up1⟩ := v.ratio_bounds b
    simp only [List.length_cons,pow_succ]
    change _*(v.value*productN l)≤_*(v.count*productA l)*_ ∧
      _*(v.count*productA l)*_ ≤ v.value*productN l*_ ∧ _≤v.value*productN l
    refine ⟨?_,?_,?_⟩
    · simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul low1 one
    · simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul up1 two
    · simpa only [mul_comm] using Nat.mul_le_mul (b.trans v.value_ge) low
end OrdowskiThree

namespace OrdowskiFamily
open OrdowskiScales

/-- A simple prime needs only one scale because its local count is (p+1)/2. -/
inductive Atom where
  | single (p : ℕ) (lower : 3≤p)
  | power (v : Component)

def Atom.value : Atom → ℕ
  | .single p _ => p | .power v => v.u
def Atom.scales : Atom → List ℕ
  | .single p _ => [p] | .power v => [v.p,v.u]
def Atom.ratio : Atom → ℚ
  | .single p _ => ((p:ℚ)+1)/p | .power v => v.ratio
def Atom.num (s : Atom) (x : ℕ) : ℕ := match s with
  | .single p _ => if p<x then p+1 else 1 | .power v => v.num x
def Atom.den (s : Atom) (x : ℕ) : ℕ := match s with
  | .single p _ => if p<x then p else 1 | .power v => v.den x
def Atom.approx (s : Atom) (x : ℕ) : ℚ := (s.num x:ℚ)/(s.den x:ℚ)

theorem Atom.pos (s : Atom) : 0 < s.value ∧ ∀ t∈s.scales, 0<t ∧ t ≤ s.value := by
  cases s with
  | single p lower => simp [value,scales]; omega
  | power v =>
    have h := v.base
    have b := v.power
    simp [value,scales]
    omega

theorem Atom.den_bounds (s : Atom) (x : ℕ) :
    0<s.num x ∧ 0<s.den x ∧ s.den x≤2*(s.scales.map (known x)).prod := by
  cases s with
  | single p lower =>
    by_cases flag : p<x <;> simp [num,den,scales,known,flag]; omega
  | power v =>
    have hh := v.base
    have hu := v.power
    refine ⟨?_,(v.den_bound x).1,?_⟩
    · change 0<v.num x
      unfold Component.num
      split
      · exact Nat.add_pos_left (mul_pos (by omega) (by omega)) _
      · split <;> omega
    · simpa [den,scales] using (v.den_bound x).2

theorem Atom.estimates (s : Atom) (x : ℕ) (px : 0<x) :
    0 ≤ s.ratio ∧ s.ratio≤2 ∧ 0 ≤ s.approx x ∧ s.approx x≤2 ∧
      (x:ℚ)*|s.ratio-s.approx x|≤2 := by
  cases s with
  | power v => exact v.estimates x px
  | single p lower =>
    have pos : 0<(p:ℚ) := by exact_mod_cast (by omega : 0<p)
    have lp : 3≤(p:ℚ) := by exact_mod_cast lower
    have bounds : 0≤((p:ℚ)+1)/p ∧ ((p:ℚ)+1)/p≤2 :=
      ⟨by positivity,(div_le_iff₀ pos).mpr (by linarith)⟩
    by_cases flag : p<x
    · simp [ratio,approx,num,den,flag,bounds.1,bounds.2]
    · simp only [ratio,approx,num,den,ite_eq_right flag,Nat.cast_one,div_one]
      refine ⟨bounds.1,bounds.2,by norm_num,by norm_num,?_⟩
      have e : ((p:ℚ)+1)/p-1=1/p := by field_simp; ring
      have xp : (x:ℚ)≤p := by exact_mod_cast (le_of_not_gt flag)
      rw [e,abs_of_pos (by positivity),mul_one_div,div_le_iff₀ pos]
      linarith

def value (l : List Atom) := (l.map Atom.value).prod
def scales (l : List Atom) := l.flatMap Atom.scales
def ratio (l : List Atom) := (l.map Atom.ratio).prod
def approx (l : List Atom) (x : ℕ) := (l.map (fun s => s.approx x)).prod
def numer (l : List Atom) (x : ℕ) := (l.map (fun s => s.num x)).prod
def denom (l : List Atom) (x : ℕ) := (l.map (fun s => s.den x)).prod

theorem family_estimates (l : List Atom) {x : ℕ} (px : 0<x) :
    0≤ratio l ∧ ratio l≤(2:ℚ)^l.length ∧ 0≤approx l x ∧ approx l x≤(2:ℚ)^l.length ∧
    (x:ℚ)*|ratio l-approx l x|≤l.length*(2:ℚ)^l.length := by
  induction l with
  | nil => simp [ratio,approx]
  | cons s l ih =>
    obtain ⟨rpos,rub,apos,aub,close⟩ := ih
    obtain ⟨sp,su,tp,tu,diff⟩ := s.estimates x px
    have xx : 0≤(x:ℚ) := by positivity
    let R := ratio l
    let A := approx l x
    have e : s.ratio*R-s.approx x*A=(s.ratio-s.approx x)*R+s.approx x*(R-A) := by ring
    have triangle := abs_add_le ((s.ratio-s.approx x)*R) (s.approx x*(R-A))
    rw [←e,abs_mul,abs_mul,abs_of_nonneg rpos,abs_of_nonneg tp] at triangle
    have t1 := mul_le_mul diff rub rpos (by norm_num)
    have t2 := mul_le_mul close tu tp (by positivity)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    change 0 ≤ s.ratio*R ∧ s.ratio*R≤_ ∧ 0 ≤ s.approx x*A ∧ s.approx x*A≤_ ∧ _
    refine ⟨mul_nonneg sp rpos,?_,mul_nonneg tp apos,?_,?_⟩
    · simpa [mul_comm] using mul_le_mul su rub rpos (by norm_num)
    · simpa [mul_comm] using mul_le_mul tu aub apos (by norm_num)
    · change (x:ℚ)*|s.ratio*R-s.approx x*A|≤_
      dsimp only [R,A] at *
      nlinarith only [mul_le_mul_of_nonneg_left triangle xx,t1,t2]

theorem family_den (l : List Atom) (x : ℕ) :
    0<numer l x ∧ 0<denom l x ∧
    denom l x≤2^l.length*((scales l).map (known x)).prod ∧
    approx l x*(denom l x:ℚ)=numer l x := by
  induction l with
  | nil => simp [numer,denom,approx,scales]
  | cons s l ih =>
    obtain ⟨un,ud,ub⟩ := s.den_bounds x
    obtain ⟨vn,vd,vb,vval⟩ := ih
    have eq : s.approx x*(s.den x:ℚ)=s.num x := by
      exact div_mul_cancel₀ _ (by exact_mod_cast ud.ne')
    refine ⟨mul_pos un vn,mul_pos ud vd,?_,?_⟩
    · simp only [List.length_cons,pow_succ,scales,List.flatMap_cons,List.map_append,List.prod_append]
      change s.den x*denom l x≤_
      simpa only [scales,mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul ub vb
    · change s.approx x*approx l x*((s.den x*denom l x:ℕ):ℚ)=((s.num x*numer l x:ℕ):ℚ)
      push_cast
      linear_combination (approx l x*denom l x)*eq+(s.num x:ℚ)*vval
end OrdowskiFamily

namespace OrdowskiFamily
open OrdowskiScales

private theorem model_error {x N b k S T : ℚ} (xp : 0≤x) (xn : x≤N) (np : 0<N)
    (kp : 1≤k) (bp : 1≤b) (bn : b≤N) (eqn : N^2=k*b*(b-1)+1) (scale : S*N=T*b) :
    x*|T^2-k*S^2|≤T^2*k := by
  have K : 0≤k := by linarith
  have delta : (k*S^2-T^2)*N^2=T^2*(k*b-1) := by
    linear_combination k*(congrArg (fun z : ℚ => z^2) scale) - T^2*eqn
  have kb : 0≤k*b-1 := by nlinarith only [mul_le_mul kp bp (by norm_num : (0:ℚ)≤1) K]
  have sign : T^2≤k*S^2 := by
    by_contra! h
    nlinarith only [delta,mul_neg_of_neg_of_pos (sub_neg.mpr h) (sq_pos_of_pos np),mul_nonneg (sq_nonneg T) kb]
  rw [abs_of_nonpos (sub_nonpos.mpr sign)]
  apply le_of_mul_le_mul_right (a:=N^2) _ (sq_pos_of_pos np)
  have xb := mul_le_mul xn bn (by linarith : 0≤b) np.le
  nlinarith only [congrArg (fun z : ℚ => x*z) delta,
    mul_le_mul_of_nonneg_left xb (mul_nonneg (sq_nonneg T) K),mul_nonneg (sq_nonneg T) xp]

private theorem separation {T k B A : ℕ} (ap : 0<A) (ns : ¬IsSquare k) :
    (1:ℚ) ≤ |(T:ℚ)^2*(B:ℚ)^2-(k:ℚ)*(A:ℚ)^2| := by
  have ne : T^2*B^2≠k*A^2 := by
    intro h
    apply ns
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(T:ℚ)*B/A,?_⟩
    rw [←pow_two,div_pow,eq_div_iff (by positivity),mul_pow]
    exact_mod_cast h.symm
  rcases lt_or_gt_of_ne ne with h|h
  · have t : (T:ℚ)^2*B^2+1≤k*(A:ℚ)^2 := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [t,neg_le_abs ((T:ℚ)^2*B^2-k*(A:ℚ)^2)]
  · have t : (k:ℚ)*A^2+1≤(T:ℚ)^2*B^2 := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [t,le_abs_self ((T:ℚ)^2*B^2-k*(A:ℚ)^2)]

theorem scale_bound (l : List Atom) {x N b k : ℕ} (xp : 0<x) (xn : x≤N) (kp : 1≤k)
    (bp : 1≤b) (ns : ¬IsSquare k) (E : N^2=k*b*(b-1)+1)
    (scale : ratio l*(N:ℚ)=((2:ℚ)^l.length)*b) :
    x≤(1+2*l.length)*k*(2^l.length)^4*(((scales l).map (known x)).prod)^2 := by
  let T := (2:ℕ)^l.length
  let S := ratio l
  let R := approx l x
  let A := numer l x
  let B := denom l x
  have tr : (T:ℚ)=(2:ℚ)^l.length := by simp [T]
  obtain ⟨sp,su,rp,ru,diff⟩ := family_estimates l xp
  rw [←tr] at su ru diff scale
  change 0≤S at sp
  change S≤(T:ℚ) at su
  change 0≤R at rp
  change R≤(T:ℚ) at ru
  change (x:ℚ)*|S-R|≤l.length*(T:ℚ) at diff
  have xx : 0≤(x:ℚ) := by positivity
  have kk : 0≤(k:ℚ) := by positivity
  have tt : 0<(T:ℚ) := by rw [tr]; positivity
  have bn : (b:ℚ)≤N := by
    apply le_of_mul_le_mul_left (a:=(T:ℚ)) _ tt
    rw [←scale]
    exact mul_le_mul_of_nonneg_right su (by positivity)
  have eqQ : (N:ℚ)^2=(k:ℚ)*b*((b:ℚ)-1)+1 := by
    exact_mod_cast (show ((N^2:ℕ):ℚ)=((k*b*(b-1)+1:ℕ):ℚ) by exact_mod_cast E)
  have er : (x:ℚ)*|(T:ℚ)^2-k*S^2|≤(T:ℚ)^2*k :=
    model_error xx (by exact_mod_cast xn) (by exact_mod_cast (xp.trans_le xn))
      (by exact_mod_cast kp) (by exact_mod_cast bp) bn eqQ scale
  have diff2 : (x:ℚ)*|(k:ℚ)*(S^2-R^2)|≤2*l.length*(T:ℚ)^2*k := by
    rw [show S^2-R^2=(S-R)*(S+R) by ring,abs_mul,abs_mul,abs_of_nonneg kk,abs_of_nonneg (add_nonneg sp rp)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul diff (show S+R≤2*(T:ℚ) by linarith)
      (add_nonneg sp rp) (by positivity)) kk]
  have err : (x:ℚ)*|(T:ℚ)^2-k*R^2|≤(1+2*l.length)*(T:ℚ)^2*k := by
    have tri := abs_add_le ((T:ℚ)^2-k*S^2) ((k:ℚ)*(S^2-R^2))
    rw [show (T:ℚ)^2-k*S^2+k*(S^2-R^2)=(T:ℚ)^2-k*R^2 by ring] at tri
    nlinarith only [er,diff2,mul_le_mul_of_nonneg_left tri xx]
  obtain ⟨ap,_,db,val⟩ := family_den l x
  change R*(B:ℚ)=A at val
  have sep := separation (T:=T) (B:=B) ap ns
  have Bp := sq_nonneg (B:ℚ)
  have unit : (1:ℚ) ≤ |(T:ℚ)^2-k*R^2| * (B:ℚ)^2 := by
    rw [←abs_of_nonneg Bp,←abs_mul,show ((T:ℚ)^2-k*R^2)*(B:ℚ)^2=(T:ℚ)^2*B^2-k*A^2 by
      nlinarith only [congrArg (fun t : ℚ => k*t^2) val]]
    exact sep
  have both : (x:ℚ)≤(1+2*l.length)*(T:ℚ)^2*k*(B:ℚ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left unit xx,mul_le_mul_of_nonneg_right err Bp]
  have result : x≤(1+2*l.length)*T^2*k*B^2 := by exact_mod_cast both
  change B≤T*_ at db
  calc
    x ≤ _ := result
    _ ≤ (1+2*l.length)*T^2*k*(T*((scales l).map (known x)).prod)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left db 2)
    _ = _ := by dsimp only [T]; ring
end OrdowskiFamily

namespace OrdowskiFamily
open OrdowskiScales

private theorem known_prod_le (x : ℕ) (l : List ℕ) (pos : ∀ u∈l, 0<u) :
    (l.map (known x)).prod ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := ih (fun u h => pos u (by simp [h]))
    have ha := pos a (by simp)
    exact Nat.mul_le_mul (by dsimp [known]; split <;> omega) hl

private theorem unknown_prod (x : ℕ) (l : List ℕ) (small : ∀ u∈l, x≤u) :
    (l.map (known x)).prod=1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have alo := small a (by simp)
    have rest := ih (fun u h => small u (by simp [h]))
    simp [known,not_lt_of_ge alo,rest]

private theorem sorted_bound (K : ℕ) (pre tail : List ℕ)
    (sorted : tail.Pairwise (·≤·)) (pos : ∀ u∈pre++tail,0<u)
    (rule : ∀ x∈tail, x≤K*(((pre++tail).map (known x)).prod)^2) :
    (pre++tail).prod≤(fun P : ℕ => K*P^3)^[tail.length] pre.prod := by
  induction tail generalizing pre with
  | nil => simp
  | cons x l ih =>
    have hx := rule x (by simp)
    have low := List.pairwise_cons.mp sorted
    have trivialTail := unknown_prod x (x::l) (by simpa using low.1)
    rw [List.map_append,List.prod_append,trivialTail,mul_one] at hx
    have knownLe := known_prod_le x pre (fun u h => pos u (List.mem_append_left _ h))
    have size := hx.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left knownLe 2))
    have pr : (pre++[x]).prod≤K*pre.prod^3 := by
      simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
      nlinarith only [Nat.mul_le_mul_left pre.prod size]
    have rest := ih (pre++[x]) low.2 (by simpa [List.append_assoc] using pos) (by
      intro y hy
      simpa [List.append_assoc] using rule y (List.mem_cons_of_mem _ hy))
    have mono : Monotone (fun P : ℕ => K*P^3) := fun _ _ h =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    rw [List.length_cons,Function.iterate_succ_apply]
    have combined := rest.trans ((mono.iterate l.length) pr)
    simpa only [List.append_assoc,List.singleton_append] using combined

private theorem iter_power (m j s : ℕ) :
    (fun P : ℕ => 2^m*P^3)^[j] (2^s)=2^((fun t : ℕ => m+t*3)^[j] s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply (f:=fun t : ℕ => m+t*3)]
    have step : 2^m*(2^s)^3=(2:ℕ)^(m+s*3) := by rw [pow_add,pow_mul]
    exact (congrArg ((fun P : ℕ => 2^m*P^3)^[j]) step).trans (ih _)

private theorem value_le_scales (v : Atom) : v.value≤v.scales.prod := by
  cases v with
  | single p lower => simp [Atom.value,Atom.scales]
  | power v =>
    simpa [Atom.value,Atom.scales] using Nat.le_mul_of_pos_left v.u (by have := v.base; omega : 0<v.p)

private theorem scale_sizes (l : List Atom) :
    0<value l ∧ value l≤(scales l).prod ∧ ∀ x∈scales l, 0<x ∧ x≤value l := by
  induction l with
  | nil => simp [value,scales]
  | cons v l ih =>
    obtain ⟨pos,big,items⟩ := ih
    have vp := v.pos
    change 0<v.value*value l ∧ v.value*value l≤_ ∧ _
    refine ⟨Nat.mul_pos vp.1 pos,?_,?_⟩
    · simp only [scales,List.flatMap_cons,List.prod_append]
      exact Nat.mul_le_mul (value_le_scales v) big
    · intro x hx
      change x∈v.scales++scales l at hx
      rcases List.mem_append.mp hx with h|h
      · exact ⟨(vp.2 x h).1,(vp.2 x h).2.trans (Nat.le_mul_of_pos_right _ pos)⟩
      · exact ⟨(items x h).1,(items x h).2.trans (Nat.le_mul_of_pos_left _ vp.1)⟩

theorem family_size (l : List Atom) {b k m p s : ℕ} (mem : p∈scales l) (first : p≤2^s)
    (kp : 1≤k) (bp : 1≤b) (ns : ¬IsSquare k) (eqn : (value l)^2=k*b*(b-1)+1)
    (scale : ratio l*(value l:ℚ)=((2:ℚ)^l.length)*b)
    (coefficient : (1+2*l.length)*k*(2^l.length)^4≤2^m) :
    value l≤2^((fun t : ℕ => m+t*3)^[((scales l).length-1)] s) := by
  let rest := ((scales l).erase p).mergeSort (·≤·)
  have p0 : rest.Perm ((scales l).erase p) := List.mergeSort_perm _ _
  have perm : (p::rest).Perm (scales l) := (p0.cons p).trans (List.perm_cons_erase mem).symm
  have sizes := scale_sizes l
  have pos (y : ℕ) (hy : y∈p::rest) := sizes.2.2 y (perm.mem_iff.mp hy)
  have bound := sorted_bound (2^m) [p] rest (List.pairwise_mergeSort' (·≤·) ((scales l).erase p))
    (fun y hy => (pos y hy).1) (by
      intro x hx
      have xp := pos x (List.mem_cons_of_mem _ hx)
      have h := scale_bound l xp.1 xp.2 kp bp ns eqn scale
      change x≤2^m*(((p::rest).map (known x)).prod)^2
      rw [(perm.map (known x)).prod_eq]
      exact h.trans (Nat.mul_le_mul_right _ coefficient))
  have len : rest.length=(scales l).length-1 := by have := perm.length_eq; simp at this; omega
  simp only [List.singleton_append,perm.prod_eq,List.prod_cons,List.prod_nil,mul_one] at bound
  have mono : Monotone (fun P : ℕ => 2^m*P^3) :=
    fun _ _ le => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
  exact sizes.2.1.trans ((bound.trans ((mono.iterate rest.length) first)).trans_eq (by
    rw [iter_power,len]))
end OrdowskiFamily

open OrdowskiThree
namespace OrdowskiFamily

def encode (v : PrimePower) : Atom :=
  if v.e=1 then .single v.p v.lower else .power (component v.p v.e v.lower v.ep)

theorem encoded_value (v : PrimePower) : (encode v).value=v.value := by
  by_cases h : v.e=1 <;> simp [encode,h,Atom.value,PrimePower.value,component]

theorem encoded_member (v : PrimePower) : v.p∈(encode v).scales := by
  by_cases h : v.e=1 <;> simp [encode,h,Atom.scales,component]

theorem encoded_ratio (v : PrimePower) : (encode v).ratio*(v.value:ℚ)=2*(v.count:ℚ) := by
  by_cases h : v.e=1
  · rw [encode,ite_eq_left h]
    simp only [Atom.ratio,PrimePower.value,h,pow_one]
    have pos : (v.p:ℚ)≠0 := by exact_mod_cast v.prime.ne_zero
    rw [div_mul_cancel₀ _ pos]
    have eqn := v.eqn
    have val : v.value=v.p := by simp [PrimePower.value,h]
    simp only [val,correction,h,show ¬Even (1:ℕ) by decide,ite_false] at eqn
    have prodEq : (v.p+1)*(2*v.count)=(v.p+1)*(v.p+1) := by nlinarith only [eqn]
    exact_mod_cast (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) prodEq).symm
  · exact (by simpa [encode,h,Atom.ratio,PrimePower.value,PrimePower.count] using ratio_count v.prime v.lower v.ep)

theorem encoded_list (l : List PrimePower) :
    value (l.map encode)=productN l ∧
    ratio (l.map encode)*(productN l:ℚ)=(2:ℚ)^l.length*(productA l:ℚ) := by
  induction l with
  | nil => simp [value,ratio,productN,productA]
  | cons v l ih =>
    obtain ⟨val,eqn⟩ := ih
    constructor
    · change (encode v).value*value (l.map encode)=v.value*productN l
      rw [encoded_value,val]
    · simp only [List.length_cons,pow_succ]
      change (encode v).ratio*ratio (l.map encode)*((v.value*productN l:ℕ):ℚ)=_*((v.count*productA l:ℕ):ℚ)
      push_cast
      linear_combination (ratio (l.map encode)*productN l)*(encoded_ratio v)+(2*v.count:ℚ)*eqn
end OrdowskiFamily

open OrdowskiThree
namespace OrdowskiFamily

def singles : List PrimePower → ℕ
  | [] => 0
  | v::l => if v.e=1 then singles l+1 else singles l

private theorem length_singles (l : List PrimePower) :
    singles l≤l.length ∧ (scales (l.map encode)).length+singles l=2*l.length := by
  induction l with
  | nil => simp [singles,scales]
  | cons v l ih =>
    have split : (scales ((v::l).map encode)).length=(encode v).scales.length+(scales (l.map encode)).length := by
      change ((encode v).scales++scales (l.map encode)).length=_
      exact List.length_append
    rw [split]
    by_cases h : v.e=1 <;> simp [singles,h,encode,Atom.scales,List.length_cons] <;> omega

private theorem count_single (v : PrimePower) (h : v.e=1) : 2*v.count=v.p+1 := by
  have e := v.eqn
  have val : v.value=v.p := by simp [PrimePower.value,h]
  simp only [val,correction,h,show ¬Even (1:ℕ) by decide,ite_false] at e
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos v.p)
  nlinarith only [e]

private theorem simple_upper (l : List PrimePower) (B : ℕ) (lower : ∀ v∈l,v.e=1 → B≤v.p) :
    2^l.length*productA l*B^(singles l) ≤ productN l*(B+1)^(singles l) := by
  induction l with
  | nil => simp [singles,productA,productN]
  | cons v l ih =>
    have tail := ih (fun w mem => lower w (List.mem_cons_of_mem _ mem))
    by_cases h : v.e=1
    · have lp := lower v (by simp) h
      have head : 2*v.count*B ≤ v.value*(B+1) := by
        rw [count_single v h]
        simp only [PrimePower.value,h,pow_one]
        nlinarith only [lp]
      simp only [singles,ite_eq_left h,List.length_cons,pow_succ]
      change _*(v.count*productA l)*_≤v.value*productN l*_
      simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul head tail
    · have head := v.repeat_upper h
      simp only [singles,ite_eq_right h,List.length_cons,pow_succ]
      change _*(v.count*productA l)*_≤v.value*productN l*_
      simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul head tail

private theorem strict_limit (l : List PrimePower) (four : l.length=4) {k B : ℕ}
    (pb : 0<B) (kp : 16<k) (bp : 0<productA l)
    (E : (productN l)^2=k*productA l*(productA l-1)+1) (lower : ∀ v∈l,v.e=1 → B≤v.p) :
    256*B^(2*singles l)<k*(B+1)^(2*singles l) := by
  let n := productN l
  let b := productA l
  let c := singles l
  have bnd := simple_upper l B lower
  rw [four] at bnd
  change 16*b*B^c≤n*(B+1)^c at bnd
  change n^2=k*b*(b-1)+1 at E
  have gt : 1<k*b := (by omega : 1<k).trans_le (Nat.le_mul_of_pos_right k bp)
  have pred : b-1+1=b := Nat.sub_add_cancel bp
  have strict : n^2<k*b^2 := by nlinarith only [gt,E,congrArg (fun t => k*b*t) pred]
  change 256*B^(2*c)<k*(B+1)^(2*c)
  apply Nat.lt_of_mul_lt_mul_left (a:=n^2)
  have ex : 2*c=c*2 := Nat.mul_comm _ _
  calc
    _ < k*b^2*(256*B^(2*c)) := Nat.mul_lt_mul_of_pos_right strict (by positivity)
    _ = k*(16*b*B^c)^2 := by rw [ex,pow_mul]; ring
    _ ≤ k*(n*(B+1)^c)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bnd 2)
    _ = _ := by rw [ex,pow_mul]; ring

def sizeBits (k : ℕ) : ℕ :=
  if k<26 then 0 else if k<43 then 418 else if k<46 then 445 else if k<68 then 1282
  else if k<82 then 1363 else if k<105 then 3874 else if k<145 then 4117 else if k<164 then 11650
  else if k<203 then 12379 else if k<227 then 13108 else if k<241 then 13837 else if k<249 then 14566
  else if k<253 then 15295 else if k<255 then 16024 else 16753

private def seedBits (k c : ℕ) : ℕ :=
  ((List.range 17).find? (fun s => decide (k*(2^s+1)^(2*c)≤256*(2^s)^(2*c)))).getD 16

private def coverage (k c : ℕ) : Prop :=
  k*4^(2*c)≤256*3^(2*c) ∨
  let s := seedBits k c
  k*(2^s+1)^(2*c)≤256*(2^s)^(2*c) ∧ (fun t : ℕ => 28+t*3)^[7-c] s ≤ sizeBits k

private instance (k c : ℕ) : Decidable (coverage k c) := by unfold coverage; infer_instance

set_option maxHeartbeats 2000000 in
private theorem coverage_blocks (i : Fin 16) : ∀ j : Fin 16,∀ c : Fin 5,coverage (16*i.val+j.val) c.val := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem dynamic_size (l : List PrimePower) (four : l.length=4) {k : ℕ}
    (kl : 16<k) (ku : k<256) (ns : ¬IsSquare k) (bp : 0<productA l)
    (E : (productN l)^2=k*productA l*(productA l-1)+1) : productN l≤2^(sizeBits k) := by
  obtain ⟨cs,lens⟩ := length_singles l
  have h := coverage_blocks ⟨k/16,by omega⟩ ⟨k%16,by omega⟩ ⟨singles l,by omega⟩
  change coverage (16*(k/16)+k%16) (singles l) at h
  rw [show 16*(k/16)+k%16=k by omega] at h
  rcases h with imp|⟨cap,bits⟩
  · exact False.elim ((not_lt_of_ge imp) (strict_limit l four (by decide : 0<3) kl bp E (fun v _ _ => v.lower)))
  let s := seedBits k (singles l)
  have small : ∃ v∈l,v.e=1 ∧ v.p<2^s := by
    by_contra! big
    exact (not_lt_of_ge cap) (strict_limit l four (by positivity : 0<2^s) kl bp E big)
  obtain ⟨v,mem,_,sm⟩ := small
  have pm : v.p∈scales (l.map encode) := List.mem_flatMap.mpr ⟨encode v,List.mem_map_of_mem mem,encoded_member v⟩
  obtain ⟨vals,rat⟩ := encoded_list l
  have d : (l.map encode).length=4 := by simpa using four
  have coef : (1+2*(l.map encode).length)*k*(2^(l.map encode).length)^4≤2^28 := by rw [d]; omega
  have size := family_size (l.map encode) pm sm.le (by omega : 1≤k) bp ns (by simpa [vals] using E)
    (by simpa [vals] using rat) coef
  rw [vals,show (scales (l.map encode)).length-1=7-singles l by omega] at size
  exact size.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bits)
end OrdowskiFamily

namespace OrdowskiWheel

/-- Least common multiple of the 2^h integers beginning immediately after b. -/
def tree : ℕ → ℕ → ℕ
  | 0,b => b+1
  | h+1,b => (tree h b).lcm (tree h (b+2^h))

theorem tree_dvd (h b x : ℕ) (low : b<x) (hi : x≤b+2^h) : x∣tree h b := by
  induction h generalizing b with
  | zero =>
    simp only [pow_zero] at hi
    have hx : x=b+1 := by omega
    simp [tree,hx]
  | succ h ih =>
    rw [tree]
    by_cases small : x≤b+2^h
    · exact (ih _ low small).trans (Nat.dvd_lcm_left ..)
    · apply Dvd.dvd.trans _ (Nat.dvd_lcm_right ..)
      apply ih _ (by omega)
      rw [pow_succ] at hi
      omega

structure Cut where
  bound : ℕ
  wheel : ℕ
  positive : 0<wheel
  covers : ∀ d, 0<d → d≤bound → d∣wheel

def firstDiv (limit n : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => limit+1
  | fuel+1,d => if n<d*d then min n (limit+1) else if n%d=0 then d else firstDiv limit n fuel (d+1)

private theorem first_spec {n limit : ℕ} (pos : 0<n) (fuel d : ℕ)
    (lo : 2≤d) (hi : d≤n.minFac) (last : d+fuel=limit+1) :
    firstDiv limit n fuel d=min n.minFac (limit+1) := by
  induction fuel generalizing d with
  | zero => simp [firstDiv]; omega
  | succ fuel ih =>
    rw [firstDiv]
    split
    · rename_i upper
      have prime : n.Prime := by
        by_contra composite
        have bad := Nat.minFac_sq_le_self pos composite
        nlinarith only [bad,Nat.pow_le_pow_left hi 2,upper]
      rw [prime.minFac_eq]
    · split
      · rename_i divides
        have := Nat.minFac_le_of_dvd lo (Nat.dvd_of_mod_eq_zero divides)
        omega
      · rename_i no
        apply ih _ (by omega) _ (by omega)
        by_contra! bad
        have eqn : d=n.minFac := by omega
        exact no (eqn ▸ Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

def find (cut : Cut) (n : ℕ) :=
  let g := n.gcd cut.wheel
  if g=1 then cut.bound+1 else firstDiv cut.bound g (cut.bound-1) 2

theorem find_spec (cut : Cut) (nontrivial : 1≤cut.bound) {n p : ℕ} (prime : p.Prime)
    (dv : p∣n) (least : ∀ d,2≤d → d∣n → p≤d) : find cut n=min p (cut.bound+1) := by
  rw [find]
  split
  · rename_i one
    by_contra! bad
    have small : p≤cut.bound := by omega
    have share := Nat.dvd_gcd dv (cut.covers _ prime.pos small)
    rw [one] at share
    have := Nat.le_of_dvd Nat.one_pos share
    have := prime.two_le
    omega
  · rename_i hn
    have gp := Nat.minFac_prime hn
    have le := least _ gp.two_le ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n cut.wheel))
    rw [first_spec (Nat.gcd_pos_of_pos_right _ cut.positive) _ _ (by decide) gp.two_le (by omega)]
    by_cases small : p≤cut.bound
    · have := Nat.minFac_le_of_dvd prime.two_le (Nat.dvd_gcd dv (cut.covers _ prime.pos small))
      omega
    · omega
end OrdowskiWheel

namespace OrdowskiWheel
private def w64 : ℕ := 1182266884102822267511361600
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem tree64 : tree 6 0=w64 := by decide +kernel
def cut64 : Cut := ⟨64,w64,by decide,fun d pos lo => by
  rw [←tree64]; exact tree_dvd 6 0 d pos lo⟩

private def w512 : ℕ := 37502641566909080909774372402973685284974612296925670251719288153975177600052224658419106726814633548114580543484744358444505293773294084252491062491589656945636456083649455529431070527198260042812115280192232693996980672000
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem tree512 : tree 9 0=w512 := by decide +kernel
def cut512 : Cut := ⟨512,w512,by decide,fun d pos lo => by
  rw [←tree512]; exact tree_dvd 9 0 d pos lo⟩

private def w4096 : ℕ := 30775068816701134298207426969956249464889492250759610008953942871958345023607415651718561640076862588289151161014914885838383595000589437531779091217718444413042260933800586775731372356680018323349333639964179046087670924256844033023976357294465609837450896293470092363846597394119591147041820947728511577908597258937440448691028574113193082192256282521623141369722116564576291006772932683843223020535777443974782766685045588727737830062549515944486076320242513264645325050850314035151522103645363855180521430199812544536785080574799545414895316213153065707391507474649948494031013979774842329773328527619587273065023375841436788087361553872383524160912781058479973203647725738216832496930699453145954860671353600141323604350756466379670010161755529634798210656938394970456954147767894958883347543933508318081176447378021037038430137948930174739191815943316377457736015204434676547529016610820783455770257348481657283825396069451069788089106264394178683874382222775691961203063164077705582770820460075660712461568134253046293493355839884813875874365360136006362392826210010012899558680116246518407899801002969488044149110244972628209061248963893120367195235629751860866410741709407480985718287351558306349152284599607390566295904113504518699900753571671949913717879782134957489931053214662957559529015781388948439423308088586244536448614340485773410276639114149202697905398516429234210131052738474334737855097823779968757304304244220362723445581122327623605272661142224349931601167857126951880680263741187519638701863179829573543524703057358108643221224920065635288859939933713033060415960979338157107720469072980604510644806045341445027645345314190890888126597045288160250428514683552233600759289271101459214666203013436741790431180840659114316559267241245075997095302435263142400000
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem tree4096 : tree 12 0=w4096 := by decide +kernel
def cut4096 : Cut := ⟨4096,w4096,by decide,fun d pos lo => by
  rw [←tree4096]; exact tree_dvd 12 0 d pos lo⟩

private def w32768 : ℕ := 2907279900485348344937662640421539294611587980764380421373608274476321461245531692434942114843712486334092013269446718950798126932520228413548286254761962735368614429085985151465263532360951438440015558804229197716579304951164534647241442018310185306129951645415512051446295935963906628675663609196450450871919831373755999120463236495189826871893995411172728421520864821759093614000877131366001333384283634685107231762093302724183240695068622510584994254162809819727725910127197566764182704454085381426275278449262375380089241899907433324069505502537276263611715083165138693298376750189830973281387261065378566212464147167737529954936907960492361120581642305406620790886366905386001541688590268339622606571660961769872783621972324946181765303293986047895944172148538483080551645845426403058354258815081035351588040811888806798546488487464184038641509759188717935722139596809866017794996312956703194901941270866053155938588349597061282276853116881365471398120608960571056763281331594906535283186328492018065780630792728173778333119239013426214097194809960982598035178379082887599199445879467057967597405029706181354164968318621418149253588273880544391180565359882338395882374846298563683227076889250259713903601369928413763464826754821329817603927852913564807420139312700652379259134764990277052786110659460610380663878153890620730090386483727427089590100492514807054508005636228552867749143650653704445556043602282803405068640113771077075498720222016577731975317863130044248200222856874791439553059017541671094264310049318381564726205023142211753213963587119617678258103688897974415341895117452414909211475196556865790983560195064900190991140314716063000659528290661362678056413168687302762893526925603664089980091611487883174110177559144471605300469817288535530609630009613431888574800508441994541923606898026805891758920488848201255980517153740049031013075729583653722835250981863996913408606875311450158561557998208276445508426184973273301330644902724728750509905327543680926321958039487336983561727566492748335348131192079320299473316530720489427638608868723523389417084152337811754862817963282303597615829552756573311130525429944475472300990928270266167729723847814594661019620188492172339612962261943724926170963126923732876203649526405699723415361021050412525156385865016517860133173420685615411986465190184860429379437396358126006858469077683562159805536270787764718474620415483513628256859767785138221591789588288675239484812530068954530133340347699488366983157445054779126758384943792087721809145024504205735457231377838004508093057656532663082258370297460927756396509584073831561642421129611405002846065432967276810308695636405488187642119514667856916856098307346699341542574263324756819116433501864954130827220019916655376136332181315533225373713529442614146670359612136003706920674603990829477491182871519094580324127847654451664975278320749608817724346740156560190328596850289109429025453051807582444568694077204528703747901247035133221774675583846369729428283981036711735581813347948903935493753767835323050155798124599495537884538010110500513066580437787330260793525065180060998295853143431273069906296413715907247516556369320904293861249338140599375529845448019537510098427106654780221083640465199566386198899089413603699780310202037743023925336576833563985870157850638607668110784905018642113939411896519432202550482923898202784274473109178303647831452448742164466746633174582451674505081504655474228275094285469921275218996255649530932412389085581168014582791646298115603677260461401994144979731476810582611572670248869579944917151339530647029927975276910147858309022551904282607137690746126368908409966719547301025727974671717340551560503871802721071232688020803013866299198392784334296162235567484848576461140442584930881221408047926185904391115805202214159462884317013153273119997119588827626631326426282926597663068630696667447615033279305413819891279480118248118619577641785911257314252432430297900251095056805441919262364319648382851861507201189758890415382764322171690755790784586412949118198414389570800882051874947391119954640011503027038354602372536548661012449850739871304573203715275691791168455663651786245585870258038482476754547326379813815197250588492415734552087982904970791360268735410411562666059866276768523370482838246268056994853218442027338804324313691393896230751356614550361457396752397981937443605208506048176925282995108221345101200093218949093368783627749005069291926041683363307192177481051612024468450011813706054050561482234936167374124200812418646195287778165698007336564482362388368012786088746485628683870839167665466973218040913441748462062262239840219420494459833926385208688981723286352061350307049245858584114897215013148477390990968533794763975343635856437336099801139093180633903389153554321502230076510117346208295746991497360738917542395632889758336063542824326609677924107636773497883892284668277185373431611289085859337048182603696620862029310791410201011115755996299308621192380740197788581724700968577009750859267834731810523742084258341864144273543119844906548603070749330023496185505714094346173509180701104902457957407980102147183664004177858306658892557270865691232946745270889247948755973065769438032076792152334731612504548570223702708289086795170441880579662194414355316410625675335946102725156363284769644487505282948365458562238588819866501890983651383664269065338447445452880992077392831913861664651857529640148080775208055703347361730540410330614983020407515397989809284538977044186118664853650079951168358497306001730428440338911878487183418656024696967994181782302773509002186448214661590691999455252094933547899486532490548950837964569753127499646199780848849703736828993404438788261953523062666922870006523957751519236438157053142718661812397326543066396659050371151350085867639137512385746250384555438557777841236466904834420170607838971770256909944523767293352800550375374957293434129406565132912420501266319394364359505820685356540413355250260319400394324862454167182190446919337427041965553664934858638107301485159323599146834878855650331461399658508758031415382131473511787515217160874495047394245468380746429446626407956566556222393106483986760395879355464187732329455101173531136755632216199984778217932848392800234170797362017841352141511953173570984326087885225086365506579771992927639766432520638130334263473356112434648947967997596107065170487722307452530249632372724238098164683503631194174543100613692218991982847108431151419743193337346463088228591301805294852448253752702308699703876978073296102028922659897373502805198933858891433484821221939419857724067481306087620752437073916155648538915417456115479391091010981413657048008352091416900545250568336083855416723418143770870191885818357112773359831847006887020765396462029257357195725034021566141364834126560500113619278012632378887587546217839976023638255048926399935517487684718251189360341225544918793522542581095906688235479598461278569624603739807107867347313655224979158410923154489779433645978084117559825769008195349651262531842122803719042436664060968715118833816194097560986707054506269980287035106948176510666875840184268860483321157700102477322440789841664078861004823530610297393238933366968257518593731496353981261535720946842308445246719746657810011201933062218965104545923009086053279414969433208399935367846670959475688684067527775027152612171232045592063002330127081064588622338106139732704430617550938947423669901299946926745817002328599113179828389156046993600511206805039907425975253313659731901786622186143112638367524892297137483010398541543915182273196168287892902984976375390024469427804431314987577207283388611965206081260534042914247229247324114403703246487669623057285800445323151812473215067563683890497844147257613862367044359820840602915612542306615920647147294686368966268103400730198066738895261874613900394601990438914746275476694813337226977390084178583919947157795386430515193569324511530457406465173102502327027295030874001514225688253371732063875923039019204775008167960410075617976556028436234935619687187013033746852896219683566528918886851799307334947455602899059502645757320583412375440980591712932932342125690348921108894276315998051456709592795746631479224576348810880785916174056289742476089011280582332728336083767108524913839860241744457389509678892912297937433713422911799580398231826783740823856186953636169981396653896669628788019215089500762858927239338179844790623454969543863304414902670314404149020566811576491231876700396648714780451239371241768289927420230590219643965755219453271617111905594592104116041255548078521907255663227608256860848782641560334169515959067362760036102304152228585354506591166710171562023794775568926352403957587363071621103603705387905859656757489139075864510409547892467187741261392210705738488839634306071698176564023894896412415410403922421293936760941661612621297116863968163813754268246545716499077182974409083977739627661506966126461139506325442158002045550398222426069219454258814370607010207090539510154410442532692728605873283564473409563144480804013580948999972943016051753408364152292119748693616278497809504658267747009949480620394980176926244926314211421622511929614810799728845858021278835273991442812838475275229246594933005116750567620094351469758359764120455341499111097409039471687314123952425781088732982418862517300644322871607554075022668999585663147498115953893086697038298163153582752447092945236424759167745974450907545369288594121209262417338356100914591212254803760517970353535451173973247004774389352274362885674569649800907356223510685613637838591109355976474375147820359814812254288392863389912078230777016604324265747651196655391148131418575549431949523618062117362791216528007181221708716650741168219803869192926244422603603442443424763370837346635099964783886198019601106136611219573299608031174864883549926622734851094660777535015795923877623697360096933487255978763808805385259067478774748009292277072974842684827553139935751651196581679166930155393585474709980661969691523065203610073663376809576139443277024022740521541045625931775009019258084983755832811258019186287144517066738255019257959873549851542065372063633226521606225284917277089295312829118501230547690862368187897073206245623244873156592249262911280365786328261503150794129789921601095337046857700171808527006172934864269667588092400948123128618456764107087500677524575588349976180152423782701038279136595565320730942888691913129052740837519199677842328447174757239900199240571580061212134488891811422630479547326645224528714177830772517710274493548184134909087370358525798281524472667385126512025139345425115122161504885631925756158979989182738043556250694866897949524610471380682583761073553605565251699165848165508519679567914323229792635657711580174576944749607809377721367947214147848178976533237565207052225049839744052606145334677456124857490950325851748177752536857947469799911218090097362712346376538989353505563620308473512160881261430702724539423722979137265384624148339874042983565725876279067371446984693474885321579764890033770635884305217036651734087795669132797402323270293039801962560907685983989590506436998649795679883040815834758330888814474815442895537088952741794252074326134738573996332875695601160409068138774360753476690808803062281391827992044397517249166519121635614422496493934516382352249642678449680994737733916505612941425901975776831857600021958460405462289205732087065711230711287854390666134991161448296151961689560586700032955564730810597934819479352274959346887818380435054109818816207807685106098074358275060508547398509585949305640766888977451337951318684083922772309767803183218664602011746308025025118760045658754457500531018506139865202868754979652420017022661088281035140623188811216602992573744152656607120681665460047490152268926164280068490355620442024821999534687467993945803317946767366450427753673678868022936690200294067431878139353942837257299128076829923210948734665299350108080609722640066862579874664155968783500898416987432982998553496321763641543716344180197958522712080226237055799706872517120581416831709283759026663860525704911975935617704706749646879108560446911102779851751184670266110548588652180473018011553767921646043408057858427557595753331584035347499700402562483086220804204103463720343017272824496834935560897219845639027223328096666513447888218109926662482559766063413119379957024698436341766123296189156629992248948501327955303512436942457451581214799298698754097918802148809956453687053283197208226783953856993706228013596429878604386517202750276421493423193437609479592007855382220415206388345394779409191678990685373063028574921152131015176576253742153676748769072130592161879969798931354317412213495490254997424786992270667212778115662808323580169796868276694935509188408284507232106800380578856427604051819561204436169570073855553965149993043101041689156527014118861760251943837123344368357372611020384915696551599378885897547339523118919930369262462084343056423898646666406288178497898810275805901619362779400300236672713185089465472765086521099339238233392026885128742710860891982043381891861182972431517281835490063734756276705014722012669801017588326343353690363958231585055823349240956335581575199694880059282528126806425107284512143809241946468959605987641330236553241501573978586160238251451923743549442513389210620230124696491846646623139351880489438885736260563960862238672820386661043613823476028075717905632359401913497415522232533598353447643821531488619146179095679909268750039237272038218124164818353024085906375062734908440988005755861953522795956375566053672330227631863466022897704194634649985767754205292725437101610852281847942565285476102950937198305176015133833667243190742853719915701272953118439933779452457472082577917479063748250012750084174438227170945211943191394991141500571075806766484428062446993192905246869351348243938057044976117889727219554109699396263891881974445753329807158387499876900309211870154200368870812257456593628711315631911108447067083314142754771824137119192903979387552917083251469204531024964370451793150746930896389491891689308581244268928798688921731701106182206957532882188687871360485808814952294868668028082535953538352028603507174977500834898419376450617128617294219603112926116436740126835915063004770878505198216630793162909329642624505661730770811757056000000
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem tree32768 : tree 15 0=w32768 := by decide +kernel
def cut32768 : Cut := ⟨32768,w32768,by decide,fun d pos lo => by
  rw [←tree32768]; exact tree_dvd 15 0 d pos lo⟩

end OrdowskiWheel

namespace OrdowskiMixed
open OrdowskiThree OrdowskiWheel

def strip (p : ℕ) : ℕ → ℕ → ℕ×ℕ
  | 0,n => (0,n)
  | f+1,n => if n%p=0 then
      let z := strip p f (n/p)
      (z.1+1,z.2)
    else (0,n)

def tailCheck (B t n b : ℕ) : Bool :=
  decide (n<(B+1)^t ∨ 2^t*b*(B+1)^t<n*B^t ∨ n*(B+1)^t<2^t*b*B^t)

def scan (cut : Cut) : ℕ → ℕ → ℕ → Bool
  | 0,n,b => decide (n≠1 ∨ b≠1)
  | t+1,n,b =>
    let p := find cut n
    if cut.bound<p then tailCheck cut.bound (t+1) n b
    else
      let z := strip p n n
      let c := (p*(p^z.1)+(if z.1%2=0 then p+2 else 2*p+1))/(2*(p+1))
      if b%c≠0 then true else scan cut t z.2 (b/c)

def screen (n b : ℕ) : Bool :=
  scan cut64 4 n b || scan cut512 4 n b || scan cut4096 4 n b || scan cut32768 4 n b

private theorem strip_correct (p m : ℕ) (np : ¬p∣m) (pp : 0<p) (fuel e : ℕ) (en : e≤fuel) :
    strip p fuel (p^e*m)=(e,m) := by
  induction fuel generalizing e with
  | zero =>
    have h : e=0 := by omega
    simp [h,strip]
  | succ fuel ih =>
    cases e with
    | zero => simp [strip,show m%p≠0 from fun h => np (Nat.dvd_of_mod_eq_zero h)]
    | succ e =>
      have ex := ih e (by omega)
      rw [pow_succ',mul_assoc]
      simp [strip,Nat.mul_div_cancel_left _ pp,ex]

theorem positive_prod (l : List PrimePower) : 0<productN l := by
  induction l with
  | nil => simp [productN]
  | cons v l ih => exact Nat.mul_pos v.pos ih

theorem positive_count (l : List PrimePower) : 0<productA l := by
  induction l with
  | nil => simp [productA]
  | cons v l ih => exact Nat.mul_pos v.nonempty ih

private theorem prime_source {t : ℕ} (ht : t.Prime) (l : List PrimePower) (h : t∣productN l) :
    ∃ v∈l,t=v.p := by
  induction l with
  | nil => exact False.elim (ht.not_dvd_one h)
  | cons v l ih =>
    change t∣v.p^v.e*productN l at h
    rcases ht.dvd_mul.mp h with head|tail
    · exact ⟨v,by simp,(Nat.dvd_prime_two_le v.prime ht.two_le).mp (ht.dvd_of_dvd_pow head)⟩
    · obtain ⟨w,hw,e⟩ := ih tail
      exact ⟨w,List.mem_cons_of_mem _ hw,e⟩

private theorem small_head (cut : Cut) (lo : 1≤cut.bound)
    (v : PrimePower) (l : List PrimePower) (ord : ∀ w∈l,v.p<w.p) :
    find cut (productN (v::l))=min v.p (cut.bound+1) := by
  have least (t : ℕ) (ht : t.Prime) (dv : t∣productN (v::l)) : v.p≤t := by
    obtain ⟨w,mem,rfl⟩ := prime_source ht _ dv
    rcases List.mem_cons.mp mem with rfl|hm
    · exact le_rfl
    · exact (ord _ hm).le
  exact find_spec cut lo v.prime ((dvd_pow_self v.p v.ep.ne').trans (dvd_mul_right v.value (productN l)))
    (fun d low dv => (least d.minFac (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd _).trans dv)).trans
      (Nat.minFac_le (by omega)))

private theorem tail_sound (B : ℕ) (l : List PrimePower) (high : ∀ v∈l,B<v.p) :
    tailCheck B l.length (productN l) (productA l)=false := by
  have bounds := list_bounds (B:=B) l (fun w h => (high w h).le)
  have lb := (list_bounds (B:=B+1) l high).2.2
  simp only [tailCheck,decide_eq_false_iff_not]
  rintro (a|b|c)
  · exact (not_lt_of_ge lb) a
  · exact (not_lt_of_ge bounds.1) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using b)
  · exact (not_lt_of_ge bounds.2.1) c

theorem scan_sound (cut : Cut) (lo : 1≤cut.bound) (l : List PrimePower)
    (ord : l.Pairwise (fun v w => v.p<w.p)) : scan cut l.length (productN l) (productA l)=false := by
  induction l with
  | nil => simp [scan,productN,productA]
  | cons v l ih =>
    obtain ⟨ord1,ord2⟩ := List.pairwise_cons.mp ord
    have spec := small_head cut lo v l ord1
    rw [List.length_cons,scan,spec]
    by_cases sm : v.p≤cut.bound
    · rw [min_eq_left (by omega),ite_eq_right (by omega)]
      have nd : ¬v.p∣productN l := by
        intro h
        obtain ⟨w,hw,eqw⟩ := prime_source v.prime l h
        have := ord1 w hw
        omega
      have ep : v.e≤productN (v::l) :=
        (Nat.lt_pow_self v.prime.one_lt).le.trans (Nat.le_mul_of_pos_right v.value (positive_prod l))
      have st := strip_correct v.p (productN l) nd v.prime.pos _ v.e ep
      change strip v.p (productN (v::l)) (productN (v::l))=_ at st
      rw [st]
      simp only
      have count : (v.p*v.p^v.e+(if v.e%2=0 then v.p+2 else 2*v.p+1))/(2*(v.p+1))=v.count := by
        simp only [←Nat.even_iff]
        rw [←show 2*(v.p+1)*v.count=v.p*v.p^v.e+(if Even v.e then v.p+2 else 2*v.p+1) from v.eqn]
        exact Nat.mul_div_cancel_left _ (by positivity)
      rw [count]
      have divides : productA (v::l)%v.count=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
      rw [ite_eq_right (not_not_intro divides),show productA (v::l)/v.count=productA l from
        Nat.mul_div_cancel_left _ v.nonempty]
      exact ih ord2
    · rw [min_eq_right (by omega),ite_eq_left (by omega)]
      apply tail_sound cut.bound (v::l)
      intro w h
      rcases List.mem_cons.mp h with rfl|mem
      · omega
      · have := ord1 w mem; omega

theorem screen_false (l : List PrimePower) (four : l.length=4)
    (ord : l.Pairwise (fun v w => v.p<w.p)) : screen (productN l) (productA l)=false := by
  unfold screen
  rw [←four,scan_sound _ (by decide) _ ord,scan_sound _ (by decide) _ ord,
    scan_sound _ (by decide) _ ord,scan_sound _ (by decide) _ ord]
  rfl
end OrdowskiMixed

namespace OrdowskiMixed
open OeisA224 OrdowskiThree

private theorem count_prod (n : ℕ) (nz : n≠0) :
    a n=∏ p ∈ n.primeFactors,a (p^(n.factorization p)) := by
  apply Nat.multiplicative_factorization a _ OeisA224.a_1 nz
  intro x y cp
  by_cases hx : x=0
  · subst x
    have := (show y=1 by simpa using cp)
    simp [this,OeisA224.a_1]
  by_cases hy : y=0
  · subst y
    have := (show x=1 by simpa using cp)
    simp [this,OeisA224.a_1]
  exact OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) cp

private theorem four_elements {α : Type} (l : List α) (len : l.length=4) :
    ∃ p q r s,l=[p,q,r,s] := by
  rcases l with _|⟨p,tl⟩
  · simp at len
  rcases tl with _|⟨q,tl⟩
  · simp at len
  rcases tl with _|⟨r,tl⟩
  · simp at len
  rcases tl with _|⟨s,tl⟩
  · simp at len
  cases tl with
  | nil => exact ⟨p,q,r,s,rfl⟩
  | cons => simp at len

theorem four_list {n : ℕ} (odd : Odd n) (card : n.primeFactors.card=4) :
    ∃ l : List PrimePower,l.length=4 ∧ l.Pairwise (fun v w => v.p<w.p) ∧
    productN l=n ∧ productA l=a n := by
  classical
  have nz : n≠0 := by rintro rfl; simp at card
  let F := n.primeFactors
  let ps := F.sort (·≤·)
  have len : ps.length=4 := (Finset.length_sort _).trans card
  obtain ⟨p,q,r,s,es⟩ := four_elements ps len
  have sorted : ps.Pairwise (·<·) := F.sortedLT_sort.pairwise
  rw [es] at sorted
  simp [List.pairwise_cons] at sorted
  have ordpq : p<q := by grind
  have ordqr : q<r := by grind
  have ordrs : r<s := by grind
  have ne1 := ordpq.ne
  have ne2 := ordqr.ne
  have ne3 := ordrs.ne
  have ne4 := (ordpq.trans ordqr).ne
  have ne5 := (ordqr.trans ordrs).ne
  have ne6 := ((ordpq.trans ordqr).trans ordrs).ne
  have FE : n.primeFactors={p,q,r,s} := by
    ext v
    have mem : v∈ps ↔ v∈n.primeFactors := Finset.mem_sort _
    rw [←mem,es]
    simp
  have prime (t : ℕ) (h : t∈n.primeFactors) := Nat.prime_of_mem_primeFactors h
  have lower (t : ℕ) (h : t∈n.primeFactors) : 3≤t := by
    have dv := Nat.dvd_of_mem_primeFactors h
    have nt : t≠2 := by rintro rfl; exact odd.not_two_dvd_nat dv
    have := (prime t h).two_le
    omega
  let pp (t : ℕ) (h : t∈n.primeFactors) : PrimePower :=
    ⟨t,n.factorization t,prime t h,lower t h,(prime t h).factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors h)⟩
  have hp : p∈n.primeFactors := by simp [FE]
  have hq : q∈n.primeFactors := by simp [FE]
  have hr : r∈n.primeFactors := by simp [FE]
  have hs : s∈n.primeFactors := by simp [FE]
  refine ⟨[pp p hp,pp q hq,pp r hr,pp s hs],rfl,?_,?_,?_⟩
  · simp [pp,ordpq,ordqr,ordrs,ordpq.trans ordqr,ordqr.trans ordrs,(ordpq.trans ordqr).trans ordrs]
  · have eqn := Nat.prod_primeFactors_pow_factorization nz
    rw [FE] at eqn
    simpa [productN,PrimePower.value,pp,ne1,ne2,ne3,ne4,ne5,ne6,mul_assoc] using eqn.symm
  · have eqn := (count_prod n nz).symm
    rw [FE] at eqn
    simpa [productA,PrimePower.value,PrimePower.count,pp,ne1,ne2,ne3,ne4,ne5,ne6,mul_assoc] using eqn
end OrdowskiMixed

namespace OrdowskiFour

private theorem predecessor_int {k u v X Y : ℤ} (hk : 4<k) (hu : 2≤u) (hv : 0<v)
    (unit : u^2-k*v^2=1) (hX : 0<X) (big : u<Y) (eqn : X^2-k*Y^2=4-k) :
    let x := u*X-k*v*Y; let y := u*Y-v*X
    0<x ∧ 0<y ∧ y<Y ∧ x^2-k*y^2=4-k ∧ u*x+k*v*y=X ∧ v*x+u*y=Y := by
  dsimp only
  have Yp : 0<Y := by omega
  have sqY : u^2 < Y^2 := by nlinarith only [mul_pos (sub_pos.mpr big) (show 0<Y+u by omega)]
  have dvdiff : (u*Y)^2-(v*X)^2 = Y^2 + (k-4)*v^2 := by
    nlinarith only [congrArg (fun z => z*Y^2) unit,congrArg (fun z => z*v^2) eqn]
  have dh : (u*X)^2-(k*v*Y)^2 = k*(Y^2-u^2)+4*u^2 := by
    nlinarith only [congrArg (fun z => z*(k*Y^2)) unit,congrArg (fun z => z*u^2) eqn]
  have x1 : 0<u*X-k*v*Y := by
    have s : (k*v*Y)^2 < (u*X)^2 := by
      nlinarith only [dh,mul_pos (show 0<k by omega) (sub_pos.mpr sqY),sq_nonneg u]
    by_contra! neg
    have := mul_self_le_mul_self (show 0≤u*X by positivity) (show u*X≤k*v*Y by omega)
    nlinarith only [this,s]
  have y1 : 0<u*Y-v*X := by
    have s : (v*X)^2 < (u*Y)^2 := by
      nlinarith only [dvdiff,sq_pos_of_pos Yp,mul_nonneg (by omega : 0≤k-4) (sq_nonneg v)]
    by_contra! neg
    have := mul_self_le_mul_self (show 0≤u*Y by positivity) (show u*Y≤v*X by omega)
    nlinarith only [this,s]
  have less : u*Y-v*X<Y := by
    have d : (v*X)^2-((u-1)*Y)^2 = 2*(u-1)*Y^2-(k-4)*v^2 := by
      nlinarith only [dvdiff]
    have z : (k-4)*v^2<Y^2 := by nlinarith only [sqY,unit,sq_nonneg v]
    have s : ((u-1)*Y)^2 < (v*X)^2 := by
      nlinarith only [d,z,mul_nonneg (by omega : 0≤2*(u-1)-1) (sq_nonneg Y)]
    by_contra! neg
    have := mul_self_le_mul_self (show 0≤v*X by positivity) (show v*X≤(u-1)*Y by linarith)
    nlinarith only [this,s]
  refine ⟨x1,y1,less,?_,?_,?_⟩
  · calc
      _ = (u^2-k*v^2)*(X^2-k*Y^2) := by ring
      _ = _ := by rw [unit,eqn,one_mul]
  · nlinarith only [congrArg (fun z => z*X) unit]
  · nlinarith only [congrArg (fun z => z*Y) unit]

theorem pell_induction {k u v : ℕ} (hk : 4<k) (hu : 2≤u) (hv : 0<v)
    (unit : u^2=k*v^2+1) (P : ℕ → ℕ → Prop)
    (seed : ∀ X Y, 0<X → 0<Y → Y≤u → X^2+k=k*Y^2+4 → P X Y)
    (forward : ∀ x y, P x y → P (u*x+k*v*y) (v*x+u*y))
    (X Y : ℕ) (hX : 0<X) (hY : 0<Y) (eqn : X^2+k=k*Y^2+4) : P X Y := by
  induction Y using Nat.strong_induction_on generalizing X with
  | ind Y ih =>
    by_cases small : Y≤u
    · exact seed X Y hX hY small eqn
    have un : (u:ℤ)^2=(k:ℤ)*v^2+1 := by exact_mod_cast unit
    have en : (X:ℤ)^2+k=(k:ℤ)*Y^2+4 := by exact_mod_cast eqn
    obtain ⟨px,py,sm,rel,upX,upY⟩ := predecessor_int
      (show 4<(k:ℤ) by exact_mod_cast hk) (show 2≤(u:ℤ) by exact_mod_cast hu)
      (show 0<(v:ℤ) by exact_mod_cast hv) (by linarith only [un])
      (show 0<(X:ℤ) by exact_mod_cast hX) (show (u:ℤ)<Y by omega) (by linarith only [en])
    let x := ((u:ℤ)*X-k*v*Y).toNat
    let y := ((u:ℤ)*Y-v*X).toNat
    have ex : (x:ℤ)=(u:ℤ)*X-k*v*Y := Int.toNat_of_nonneg px.le
    have ey : (y:ℤ)=(u:ℤ)*Y-v*X := Int.toNat_of_nonneg py.le
    rw [←ex,←ey] at rel upX upY
    have enat : x^2+k=k*y^2+4 := by
      exact_mod_cast (show (x:ℤ)^2+k=(k:ℤ)*y^2+4 by linarith only [rel])
    have ux : u*x+k*v*y=X := by exact_mod_cast upX
    have uy : v*x+u*y=Y := by exact_mod_cast upY
    have prev := ih y (by omega) x (by omega) (by omega) enat
    simpa only [ux,uy] using forward x y prev

end OrdowskiFour

namespace OrdowskiFour

private theorem det_bound {P Q H k X Y D : ℤ} (hp : 0<P) (hq : 0<Q)
    (hk : 4<k) (hx : 0<X) (low : Q≤Y) (high : Y<H)
    (norm : D=P^2-k*Q^2) (eqn : X^2-k*Y^2=4-k)
    (approx : |D| * H ≤ 4*P) (scale : (k-4)*Q ≤ 18*P) : |P*Y-Q*X| ≤ 22 := by
  have yp : 0<Y := by omega
  have id : (P*Y-Q*X)*(P*Y+Q*X)=D*Y^2+(k-4)*Q^2 := by
    rw [norm]
    nlinarith only [congrArg (fun z => Q^2*z) eqn]
  have den : 0<P*Y+Q*X := by positivity
  have d1 := (mul_le_mul_of_nonneg_left high.le (abs_nonneg D)).trans approx
  have d2 := mul_le_mul_of_nonneg_right d1 yp.le
  have s1 := mul_le_mul scale low hq.le (show 0≤18*P by positivity)
  have ub := mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg Y)
  have lb := mul_le_mul_of_nonneg_right (neg_le_abs D) (sq_nonneg Y)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right (a := P*Y+Q*X) _ den
    nlinarith only [id,d2,lb,mul_nonneg (show 0≤k-4 by omega) (sq_nonneg Q),mul_pos hq hx,mul_pos hp yp]
  · apply le_of_mul_le_mul_right (a := P*Y+Q*X) _ den
    nlinarith only [id,d2,s1,ub,mul_pos hq hx]

def recover (test : ℕ → ℕ → Bool) (k P Q H u D t w : ℤ) : Bool :=
  let xn := P*t+k*Q*w
  let yn := Q*t+P*w
  let x := xn/D
  let y := yn/D
  if xn%D=0 ∧ yn%D=0 ∧ 0<x ∧ Q≤y ∧ y<H ∧ y≤u then test x.toNat y.toNat else true

def detCheck (test : ℕ → ℕ → Bool) (k P Q H u D w : ℤ) : Bool :=
  let z := k*w^2-(k-4)*D
  let t := z.sqrt
  if t^2=z then recover test k P Q H u D t w && recover test k P Q H u D (-t) w else true

def band (test : ℕ → ℕ → Bool) (k u P Q H : ℤ) : Bool :=
  let D := P^2-k*Q^2
  decide (0<P ∧ 0<Q ∧ D≠0 ∧ |D| * H≤4*P ∧ (k-4)*Q≤18*P) &&
    (List.range 45).all (fun i => detCheck test k P Q H u D ((i:ℤ)-22))

theorem band_sound {test : ℕ → ℕ → Bool} {k u P Q H X Y : ℤ}
    (ok : band test k u P Q H = true) (hk : 4<k) (hx : 0<X) (low : Q≤Y)
    (high : Y<H) (bound : Y≤u) (eqn : X^2-k*Y^2=4-k) : test X.toNat Y.toNat = true := by
  let D := P^2-k*Q^2
  let w := P*Y-Q*X
  let t := P*X-k*Q*Y
  obtain ⟨bounds,scanned⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hp,hq,dnz,near,scale⟩ := of_decide_eq_true bounds
  have wb : |w| ≤ 22 := det_bound hp hq hk hx low high (D:=D) rfl eqn near scale
  have norm : t^2=k*w^2-(k-4)*D := by
    dsimp [t,w,D]
    nlinarith only [congrArg (fun z => (P^2-k*Q^2)*z) eqn]
  have ex : P*t+k*Q*w=D*X := by dsimp [t,w,D]; ring
  have ey : Q*t+P*w=D*Y := by dsimp [t,w,D]; ring
  let i := (w+22).toNat
  have h := abs_le.mp wb
  have ei : (i:ℤ)-22=w := by dsimp [i]; omega
  have ci : i<45 := by dsimp [i]; omega
  have localCheck := List.all_eq_true.mp scanned i (List.mem_range.mpr ci)
  change detCheck test k P Q H u D ((i:ℤ)-22)=true at localCheck
  rw [ei] at localCheck
  unfold detCheck at localCheck
  rw [←norm] at localCheck
  have root : (t^2).sqrt=|t| := by rw [pow_two,Int.sqrt_eq,Int.natCast_natAbs]
  dsimp only at localCheck
  simp only [root,sq_abs,ite_true] at localCheck
  have both := Bool.and_eq_true_iff.mp localCheck
  have good : recover test k P Q H u D t w = true := by
    by_cases pos : 0≤t
    · simpa [abs_of_nonneg pos] using both.1
    · simpa [abs_of_neg (lt_of_not_ge pos)] using both.2
  have dx : (D*X)/D=X := Int.mul_ediv_cancel_left _ dnz
  have dy : (D*Y)/D=Y := Int.mul_ediv_cancel_left _ dnz
  simpa [recover,ex,ey,dx,dy,hx,low,high,bound] using good

def bands (test : ℕ → ℕ → Bool) (k u : ℕ) : List (ℕ×ℕ) → ℕ → ℕ → Bool
  | [], _, Q => decide (u<Q)
  | (R,H)::tail, P, Q => if u<Q then true
      else band test k u P Q H && bands test k u tail R H

theorem bands_sound {test : ℕ → ℕ → Bool} {k u X Y : ℕ}
    (hk : 4<k) (hx : 0<X) (bound : Y≤u) (eqn : X^2+k=k*Y^2+4)
    (l : List (ℕ×ℕ)) (P Q : ℕ) (low : Q≤Y) (yes : bands test k u l P Q = true) :
    test X Y = true := by
  induction l generalizing P Q with
  | nil =>
    have bad : u<Q := of_decide_eq_true yes
    omega
  | cons head tail ih =>
    obtain ⟨R,H⟩ := head
    have hqu : ¬u<Q := by omega
    rw [bands,ite_eq_right hqu] at yes
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp yes
    by_cases high : Y<H
    · have eqz : (X:ℤ)^2+k=(k:ℤ)*Y^2+4 := by exact_mod_cast eqn
      exact band_sound first (by exact_mod_cast hk) (X:=(X:ℤ)) (Y:=(Y:ℤ))
        (by exact_mod_cast hx) (by exact_mod_cast low) (by exact_mod_cast high)
        (by exact_mod_cast bound) (by linarith only [eqz])
    · exact ih R H (by omega) rest

end OrdowskiFour

namespace OrdowskiMixed

def orbitLimit (k : ℕ) : ℕ := 2^(OrdowskiFamily.sizeBits k+1)

def step (k u v : ℕ) (z : ℕ×ℕ) : ℕ×ℕ :=
  (u*z.1+k*v*z.2,v*z.1+u*z.2)

def point (_k : ℕ) (z : ℕ×ℕ) : Bool :=
  if z.1%4=2 ∧ z.2%2=1 then screen (z.1/2) ((z.2+1)/2) else true

def AllGood (k u v : ℕ) (z : ℕ×ℕ) : Prop :=
  ∀ j : ℕ, ((step k u v)^[j] z).2≤orbitLimit k → point k ((step k u v)^[j] z)=true

theorem good_next {k u v : ℕ} {z : ℕ×ℕ} (good : AllGood k u v z) : AllGood k u v (step k u v z) := by
  intro j
  simpa only [Function.iterate_succ_apply] using good (j+1)
end OrdowskiMixed

namespace OrdowskiMixed

structure Packet where
  u : ℕ
  v : ℕ
  rays : List (ℕ×ℕ)
  seeds : List (ℕ×ℕ)

/-- Binary powering of the positive Pell unit, applied to the starting vector. -/
def leap (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ×ℕ → ℕ×ℕ
  | 0,_,_,_,z => z
  | f+1,u,v,j,z =>
    if j=0 then z else
    leap k f (u^2+k*v^2) (2*u*v) (j/2) (if j%2=0 then z else step k u v z)

private theorem double_step (k u v : ℕ) :
    step k (u^2+k*v^2) (2*u*v)=(step k u v)^[2] := by
  funext z
  apply Prod.ext <;> simp [step,Function.iterate_succ_apply] <;> ring

theorem leap_eq (k fuel u v j : ℕ) (z : ℕ×ℕ) (bound : j<2^fuel) :
    leap k fuel u v j z=(step k u v)^[j] z := by
  induction fuel generalizing u v j z with
  | zero =>
    have zero : j=0 := by simpa using bound
    simp [leap,zero]
  | succ fuel ih =>
    rw [leap]
    split
    · simp [*]
    · have small : j/2<2^fuel := by rw [pow_succ] at bound; omega
      rw [ih _ _ _ _ small,double_step,←Function.iterate_mul]
      split
      · have id : 2*(j/2)=j := by omega
        rw [id]
      · have id : j=2*(j/2)+1 := by omega
        conv_rhs => rw [id,Function.iterate_succ_apply]

/-- Separate coordinates keep long proof-checker reductions small. -/
def window (k u v : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | f+1,x,y => (if x%4=2 ∧ y%2=1 then screen (x/2) ((y+1)/2) else true) &&
      window k u v f (u*x+k*v*y) (v*x+u*y)

private theorem window_ok {k u v : ℕ} (f : ℕ) (z : ℕ×ℕ) (ok : window k u v f z.1 z.2=true)
    (j : ℕ) (small : j<f) : point k ((step k u v)^[j] z)=true := by
  induction f generalizing z j with
  | zero => omega
  | succ f ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero => exact first
    | succ j => rw [Function.iterate_succ_apply]; exact ih _ rest _ (by omega)

def blockAt (k u v width j : ℕ) (z : ℕ×ℕ) : Bool :=
  let s := leap k 14 u v (j*width) z
  window k u v width s.1 s.2

def pastEnd (k u v width blocks : ℕ) (z : ℕ×ℕ) : Bool :=
  decide (orbitLimit k<(leap k 14 u v (blocks*width) z).2)

theorem block_cover {k u v width blocks : ℕ} {z : ℕ×ℕ} (hu : 0<u) (wp : 0<width)
    (short : blocks*width<2^14) (last : pastEnd k u v width blocks z=true)
    (checks : ∀ j : Fin blocks,blockAt k u v width j.val z=true) : AllGood k u v z := by
  intro j lower
  have mono (j : ℕ) (s : ℕ×ℕ) : s.2≤((step k u v)^[j] s).2 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((Nat.le_mul_of_pos_left _ hu).trans (Nat.le_add_left _ _))
  have big := of_decide_eq_true last
  change orbitLimit k<(leap k 14 u v (blocks*width) z).2 at big
  rw [leap_eq _ _ _ _ _ _ short] at big
  have small : j<blocks*width := by
    by_contra! ge
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le ge
    rw [hm,add_comm,Function.iterate_add_apply] at lower
    have le := (mono m ((step k u v)^[blocks*width] z)).trans lower
    omega
  have bi := (Nat.div_lt_iff_lt_mul wp).mpr small
  have check := checks ⟨j/width,bi⟩
  change window k u v width _ _=true at check
  let s := leap k 14 u v (j/width*width) z
  have loc := window_ok width s check (j%width) (Nat.mod_lt _ wp)
  have ix : j/width*width≤j := Nat.div_mul_le_self _ _
  have hs : s=(step k u v)^[j/width*width] z := leap_eq _ _ _ _ _ _ (ix.trans_lt (small.trans short))
  rw [hs,←Function.iterate_add_apply,show j%width+j/width*width=j by
    simpa only [Nat.mul_comm width] using Nat.mod_add_div j width] at loc
  exact loc

theorem packet_blocks {k : ℕ} (c : Packet) (hk : 4<k)
    (good : 2≤c.u ∧ 0<c.v ∧ c.u^2=k*c.v^2+1)
    (covers : OrdowskiFour.bands (fun x y => c.seeds.contains (x,y)) k c.u c.rays k.sqrt 1=true)
    (seeds : ∀ z∈c.seeds,AllGood k c.u c.v z)
    {X Y : ℕ} (hx : 0<X) (hy : 0<Y) (size : Y≤orbitLimit k) (eqn : X^2+k=k*Y^2+4) :
    point k (X,Y)=true := by
  obtain ⟨hu,hv,unit⟩ := good
  have starts (x y : ℕ) (px : 0<x) (py : 0<y) (sm : y≤c.u) (eq : x^2+k=k*y^2+4) :
      AllGood k c.u c.v (x,y) := by
    apply seeds
    exact List.contains_iff_mem.mp (OrdowskiFour.bands_sound hk px sm eq c.rays k.sqrt 1 py covers)
  exact (OrdowskiFour.pell_induction hk hu hv unit (fun x y => AllGood k c.u c.v (x,y)) starts
    (fun _ _ h => good_next h) X Y hx hy eqn) 0 size

def NoPoint (k : ℕ) : Prop := ∀ X Y : ℕ, 0<X → 0<Y → Y≤orbitLimit k →
  X^2+k=k*Y^2+4 → point k (X,Y)=true
end OrdowskiMixed

open OeisA224 OrdowskiThree OrdowskiFamily
namespace OrdowskiMixed

theorem finish (complete : ∀ k,16<k → k<256 → IsSquare k ∨ NoPoint k) :
    ∀ n k : ℕ, Odd n → n.primeFactors.card = 4 →
      16 < k → k < 256 → n^2 ≠ k * OeisA224.a n * (OeisA224.a n - 1) + 1 := by
  intro n k odd card kl ku eqn
  obtain ⟨l,four,ord,nv,av⟩ := four_list odd card
  have cnt := positive_count l
  have eqL : (productN l)^2=k*productA l*(productA l-1)+1 := by rwa [nv,av]
  have big := (list_bounds (B:=3) l (fun t _ => t.lower)).2.2
  rw [four,nv] at big
  change 81≤n at big
  have bp : 0<a n := av ▸ cnt
  have ns : ¬IsSquare k := by
    rintro ⟨t,ht⟩
    exact OMA.RoughSquares.impossible_square (by omega : 0<n) bp
      (by simpa only [pow_two] using ht.symm) (by omega : 4<k) (by omega)
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using eqn)
  have limit := dynamic_size l four kl ku ns cnt eqL
  rw [nv] at limit
  have bn : a n≤n := by
    by_contra! less
    have le := Nat.pow_le_pow_left (show n≤a n-1 by omega) 2
    have mid := Nat.mul_le_mul (show a n-1≤a n by omega) (le_refl (a n-1))
    have more := Nat.le_mul_of_pos_left (a n*(a n-1)) (show 0<k by omega)
    nlinarith only [eqn,le,mid,more]
  have ymax : 2*a n-1≤orbitLimit k :=
    ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ bn)).trans
      ((Nat.mul_le_mul_left 2 limit).trans_eq (pow_succ' (2:ℕ) (sizeBits k)).symm)
  have norm : (2*n)^2+k=k*(2*a n-1)^2+4 := by
    zify [show 1≤a n by omega,show 1≤2*a n by omega] at eqn ⊢
    linear_combination 4*eqn
  obtain sq|points := complete k kl ku
  · exact ns sq
  have passed := points (2*n) (2*a n-1) (by omega) (by omega) ymax norm
  have parity : 2*n%4=2 := by obtain ⟨j,h⟩ := odd; omega
  have yp : (2*a n-1)%2=1 := by omega
  have pass : screen n (a n)=true := by simpa [point,parity,yp,show 2*a n-1+1=2*a n by omega] using passed
  have fail := screen_false l four ord
  rw [nv,av,pass] at fail
  exact Bool.false_ne_true fail.symm
end OrdowskiMixed

#print axioms OrdowskiMixed.finish

end OrdowskiExternalMid
