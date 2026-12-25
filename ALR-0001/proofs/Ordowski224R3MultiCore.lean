import Ordowski224AlignedDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: namespace isolation; original residueCount via local alias; narrowed imports; generalized finish by removing unused hypotheses; split proof into core + quotient groups.
-/

set_option exponentiation.threshold 10000
namespace Ordowski224.R3Ext
namespace OeisA224
abbrev a := Ordowski224.residueCount
end OeisA224
/-- The exact cleared equation with at least two repeated factors.
The original proof does not use the extra high-exponent or small-prime hypothesis. -/
def ManyRepeated : Prop := ∀ p q r e f g k : ℕ, p.Prime → q.Prime → r.Prime →
  3 ≤ p → p < q → q < r → 0 < e → 0 < f → 0 < g →
  ¬(f=1 ∧ g=1 ∨ e=1 ∧ g=1 ∨ e=1 ∧ f=1) →
  25 < k → k < 214 → ¬IsSquare k →
  let D := 8*(p+1)*(q+1)*(r+1)
  let C := (p*p^e+(if Even e then p+2 else 2*p+1)) *
    (q*q^f+(if Even f then q+2 else 2*q+1)) * (r*r^g+(if Even g then r+2 else 2*r+1))
  D^2*((p^e*q^f*r^g)^2-1) ≠ k*C*(C-D)

/-!
The remaining three-odd-prime repeated-exponent branch of Ordowski's conjecture.
Credit: @ECqwq, with Codex. Thomas Ordowski posed the conjecture (OEIS A000224).
The imported prime-power count formula is due to @HudZah.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.H2.R1.lean

A rational approximation to the normalized count freezes each of the three local
factors at the scales p and p^e. Integer separation at a nonsquare quotient
bounds all six scales. Put X=2N, Y=2b-1 to obtain X²-kY²=4-k.
A positive Pell unit reduces all solutions to small seeds. Rational approximation
intervals and a determinant bound certify the seed list. Each consecutive orbit
block is kernel checked using binary powering, exact local counts and the
remaining large-prime ratios. The sieve proofs require at most one simple
exponent, and do not need the further lower bound on the largest exponent.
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
  · by_cases g : v.p<x
    · simp [h,g]; omega
    · simp [h,g]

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
      ; ring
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
      ; ring
    change (x:ℚ)*|R-1|≤2
    rw [delta,abs_div,abs_of_pos (mul_pos pd uu),mul_div_assoc',div_le_iff₀ (mul_pos pd uu)]
    rcases le_total (u:ℚ) c with le|le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)]
      nlinarith only [mul_le_mul xu cc cp uu.le,mul_nonneg xx.le uu.le,uu.le]
    · rw [abs_of_nonpos (sub_nonpos.mpr le)]
      nlinarith only [mul_le_mul_of_nonneg_right px uu.le,mul_nonneg xx.le cp,uu.le,
        mul_nonneg (show 0≤(p:ℚ) by positivity) uu.le]

end OrdowskiScales

namespace OrdowskiScales

private theorem triple_close {x a b c d e f : ℚ} (hx : 0≤x)
    (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (he : 0≤e)
    (b2 : b≤2) (c2 : c≤2) (d2 : d≤2) (e2 : e≤2)
    (one : x*|a-d|≤2) (two : x*|b-e|≤2) (three : x*|c-f|≤2) :
    x*|a*b*c-d*e*f|≤24 := by
  have tri : |a*b*c-d*e*f| ≤ |a-d| * b*c + d*|b-e| * c + d*e*|c-f| := by
    rw [show a*b*c-d*e*f=(a-d)*b*c+d*(b-e)*c+d*e*(c-f) by ring]
    calc
      _ ≤ |(a-d)*b*c+d*(b-e)*c|+|d*e*(c-f)| := abs_add_le _ _
      _ ≤ |(a-d)*b*c|+|d*(b-e)*c|+|d*e*(c-f)| := by gcongr; exact abs_add_le _ _
      _ = _ := by simp only [abs_mul,abs_of_nonneg hb,abs_of_nonneg hc,abs_of_nonneg hd,abs_of_nonneg he]
  have h1 := mul_le_mul (mul_le_mul one b2 hb (by norm_num)) c2 hc (by norm_num)
  have h2 := mul_le_mul (mul_le_mul two d2 hd (by norm_num)) c2 hc (by norm_num)
  have h3 := mul_le_mul (mul_le_mul three d2 hd (by norm_num)) e2 he (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left tri hx,h1,h2,h3]

private theorem equation_error {n b x k S : ℚ} (hn : 0<n) (hx : 0≤x) (xn : x≤n)
    (hk : 1≤k) (hb : 1≤b) (bs : b≤n)
    (E : n^2=k*b*(b-1)+1) (ratio : S*n=8*b) :
    x*|64-k*S^2|≤64*k := by
  have id : (k*S^2-64)*n^2=64*k*b-64 := by
    nlinarith only [E,congrArg (fun t : ℚ => k*t^2) ratio]
  have sign : 64≤k*S^2 := by
    by_contra! h
    nlinarith only [id,mul_neg_of_neg_of_pos (sub_neg.mpr h) (sq_pos_of_pos hn),
      mul_le_mul hk hb (by norm_num) (by linarith)]
  rw [abs_of_nonpos (sub_nonpos.mpr sign)]
  apply le_of_mul_le_mul_right (a := n^2) _ (sq_pos_of_pos hn)
  have xb := mul_le_mul xn bs (by linarith : 0≤b) hn.le
  nlinarith only [congrArg (fun t : ℚ => x*t) id,
    mul_le_mul_of_nonneg_left xb (show 0≤64*k by linarith),hx]

private theorem separated {k T B : ℕ} (bt : 0<T) (ns : ¬IsSquare k) :
    (1:ℚ) ≤ |64*(B:ℚ)^2-(k:ℚ)*(T:ℚ)^2| := by
  have ne : 64*B^2≠k*T^2 := by
    intro eq
    apply ns
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨8*(B:ℚ)/T,?_⟩
    rw [←pow_two,div_pow,eq_div_iff (by positivity)]
    have h : (64:ℚ)*(B:ℚ)^2=k*(T:ℚ)^2 := by exact_mod_cast eq
    nlinarith only [h]
  rcases lt_or_gt_of_ne ne with h|h
  · have h' : 64*(B:ℚ)^2+1 ≤ k*(T:ℚ)^2 := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [h',neg_le_abs (64*(B:ℚ)^2-k*(T:ℚ)^2)]
  · have h' : k*(T:ℚ)^2+1 ≤ 64*(B:ℚ)^2 := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [h',le_abs_self (64*(B:ℚ)^2-k*(T:ℚ)^2)]

/-- The next base or power is at most 2^23 times the squared product of earlier scales. -/
theorem scale_gap (v w z : Component) {n b k x : ℕ} (xp : 0<x) (xn : x≤n)
    (hk : 25<k) (ku : k<214) (ns : ¬IsSquare k) (hb : 1≤b)
    (eqn : n^2=k*b*(b-1)+1)
    (ratio : v.ratio*w.ratio*z.ratio*n = 8*(b:ℚ)) :
    x≤2^23*((known x v.p*known x v.u)*(known x w.p*known x w.u)*(known x z.p*known x z.u))^2 := by
  let S := v.ratio*w.ratio*z.ratio
  let R := v.approx x*w.approx x*z.approx x
  let B := v.den x*w.den x*z.den x
  let T := v.num x*w.num x*z.num x
  obtain ⟨vp,v2,va,va2,vc⟩ := v.estimates x xp
  obtain ⟨wp,w2,wa,wa2,wc⟩ := w.estimates x xp
  obtain ⟨zp,z2,za,za2,zc⟩ := z.estimates x xp
  have xx : 0≤(x:ℚ) := by positivity
  have diff : (x:ℚ)*|S-R|≤24 := triple_close xx wp zp va wa w2 z2 va2 wa2 vc wc zc
  have Sp : 0≤S := mul_nonneg (mul_nonneg vp wp) zp
  have Rp : 0≤R := mul_nonneg (mul_nonneg va wa) za
  have S8 : S≤8 := (mul_le_mul (mul_le_mul v2 w2 wp (by norm_num)) z2 zp (by norm_num)).trans (by norm_num)
  have R8 : R≤8 := (mul_le_mul (mul_le_mul va2 wa2 wa (by norm_num)) za2 za (by norm_num)).trans (by norm_num)
  have hnb : (b:ℚ)≤n := by nlinarith only [ratio,mul_le_mul_of_nonneg_right S8 (show (0:ℚ)≤n by positivity)]
  have er : (x:ℚ)*|64-k*S^2|≤64*k := equation_error (by exact_mod_cast (show 0<n by omega))
    xx (by exact_mod_cast xn) (by exact_mod_cast (show 1≤k by omega)) (by exact_mod_cast hb)
    hnb (by exact_mod_cast (show (n:ℚ)^2=k*(b:ℚ)*(b-1)+1 by exact_mod_cast
      (show ((n^2:ℕ):ℚ)=((k*b*(b-1)+1:ℕ):ℚ) by exact_mod_cast eqn))) ratio
  have kk : 0≤(k:ℚ) := by positivity
  have diff2 : (x:ℚ)*|(k:ℚ)*(S^2-R^2)| ≤ 384*k := by
    rw [show S^2-R^2=(S-R)*(S+R) by ring,abs_mul,abs_mul,abs_of_nonneg kk,abs_of_nonneg (add_nonneg Sp Rp)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul diff (show S+R≤16 by linarith)
      (add_nonneg Sp Rp) (by norm_num)) kk]
  have err : (x:ℚ)*|64-k*R^2| ≤ 448*k := by
    have tri := abs_add_le (64-(k:ℚ)*S^2) (k*(S^2-R^2))
    rw [show (64-(k:ℚ)*S^2)+k*(S^2-R^2)=64-k*R^2 by ring] at tri
    nlinarith only [er,diff2,mul_le_mul_of_nonneg_left tri xx]
  obtain ⟨vb,vd⟩ := v.den_bound x
  obtain ⟨wb,wd⟩ := w.den_bound x
  obtain ⟨zb,zd⟩ := z.den_bound x
  have val : R*(B:ℚ)=T := by
    dsimp [R,B,T,Component.approx]
    push_cast
    field_simp
  have posnum (s : Component) : 0<s.num x := by
    have hh := s.base
    have uu := s.power
    unfold Component.num
    split
    · exact Nat.add_pos_left (mul_pos (by omega) (by omega)) _
    · split <;> omega
  have sg := separated (B:=B) (mul_pos (mul_pos (posnum v) (posnum w)) (posnum z)) ns
  have Bpos : 0≤(B:ℚ)^2 := sq_nonneg _
  have unit : (1:ℚ) ≤ |64-k*R^2| * (B:ℚ)^2 := by
    rw [←abs_of_nonneg Bpos,←abs_mul,show (64-(k:ℚ)*R^2)*(B:ℚ)^2=64*(B:ℚ)^2-k*(T:ℚ)^2 by
      nlinarith only [congrArg (fun t : ℚ => k*t^2) val]]
    exact sg
  have gapLower := mul_le_mul_of_nonneg_left unit xx
  have gapUpper := mul_le_mul_of_nonneg_right err Bpos
  have smallQ : (x:ℚ)≤448*k*(B:ℚ)^2 := by nlinarith only [gapLower,gapUpper]
  have small : x≤448*k*B^2 := by exact_mod_cast smallQ
  have db := Nat.mul_le_mul (Nat.mul_le_mul vd wd) zd
  change B≤_ at db
  exact small.trans ((Nat.mul_le_mul (show 448*k≤448*213 by omega) (Nat.pow_le_pow_left db 2)).trans (by
    ring_nf
    omega))

end OrdowskiScales

namespace OrdowskiScales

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

private theorem iterate_power (j s : ℕ) :
    (fun P : ℕ => 2^23*P^3)^[j] (2^s)=2^((fun t : ℕ => 23+t*3)^[j] s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply (f:=fun t : ℕ => 23+t*3)]
    have step : 2^23*(2^s)^3=(2:ℕ)^(23+s*3) := by rw [pow_add,pow_mul]
    exact (congrArg ((fun P : ℕ => 2^23*P^3)^[j]) step).trans (ih _)

theorem six_scale_bound (v w z : Component) {b k : ℕ} (hk : 25<k) (ku : k<214)
    (ns : ¬IsSquare k) (hb : 1≤b) (eqn : (v.u*w.u*z.u)^2=k*b*(b-1)+1)
    (ratio : v.ratio*w.ratio*z.ratio*(v.u*w.u*z.u:ℕ) = 8*(b:ℚ)) :
    v.u*w.u*z.u≤2^8372 := by
  let n := v.u*w.u*z.u
  let l := [v.p,v.u,w.p,w.u,z.p,z.u]
  let l' := l.mergeSort (·≤·)
  have perm : l'.Perm l := List.mergeSort_perm _ _
  have posa (a : Component) : 0<a.p ∧ 0<a.u := by have := a.base; have := a.power; omega
  have P := posa v
  have Q := posa w
  have R := posa z
  have ub : v.u≤n ∧ w.u≤n ∧ z.u≤n := by
    dsimp [n]
    exact ⟨(Nat.le_mul_of_pos_right v.u Q.2).trans (Nat.le_mul_of_pos_right _ R.2),
      (Nat.le_mul_of_pos_left w.u P.2).trans (Nat.le_mul_of_pos_right _ R.2),
      Nat.le_mul_of_pos_left _ (mul_pos P.2 Q.2)⟩
  have pos (y : ℕ) (hy : y∈l') : 0<y ∧ y≤n := by
    have h := perm.mem_iff.mp hy
    simp [l] at h
    have hv := v.power
    have hw := w.power
    have hz := z.power
    omega
  have bound := sorted_bound (2^23) [] l' (List.pairwise_mergeSort' (·≤·) l)
    (fun y hy => (pos y hy).1) (by
      intro x hx
      have h := scale_gap v w z (pos _ hx).1 (pos _ hx).2 hk ku ns hb eqn ratio
      simp only [List.nil_append]
      rw [(perm.map (known x)).prod_eq]
      simpa [l,mul_assoc] using h)
  have len : l'.length=6 := perm.length_eq.trans rfl
  rw [List.nil_append,perm.prod_eq,len,List.prod_nil] at bound
  have exponent : (fun t : ℕ => 23+t*3)^[6] 0=8372 := by decide
  have num := (iterate_power 6 0).trans (congrArg (fun s : ℕ => (2:ℕ)^s) exponent)
  rw [pow_zero] at num
  rw [num] at bound
  have hle : v.u*w.u*z.u≤(v.u*w.u*z.u)*(v.p*w.p*z.p) :=
    Nat.le_mul_of_pos_right _ (mul_pos (mul_pos P.1 Q.1) R.1)
  exact hle.trans (by simpa [l,mul_comm,mul_left_comm,mul_assoc] using bound)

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
  by
    simpa only [localNum,correction,pow_succ,Nat.mul_comm p] using
      Ordowski224.residueCount_odd_prime_power hp (hp.odd_of_ne_two (by omega)) e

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

def denominator (p q r : ℕ) := 8*(p+1)*(q+1)*(r+1)
def numerator (p q r e f g : ℕ) := localNum p e*localNum q f*localNum r g

theorem restore_equation {N D C b k : ℕ} (dn : 0<D) (nn : 0<N) (_bp : 0<b)
    (mulEq : C=D*b) (eqn : D^2*(N^2-1)=k*C*(C-D)) :
    N^2=k*b*(b-1)+1 := by
  have diff : C-D=D*(b-1) := by rw [mulEq,Nat.mul_sub_left_distrib,mul_one]
  rw [diff,mulEq,show k*(D*b)*(D*(b-1))=D^2*(k*b*(b-1)) by ring] at eqn
  have red := Nat.eq_of_mul_eq_mul_left (pow_pos dn 2) eqn
  have pos := pow_pos nn 2
  omega

theorem bounded_equation {p q r e f g k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (po : 3≤p) (pq : p<q) (qr : q<r)
    (he : 0<e) (hf : 0<f) (hg : 0<g) (kl : 25<k) (ku : k<214) (ns : ¬IsSquare k)
    (eqn : (denominator p q r)^2*((p^e*q^f*r^g)^2-1) =
      k*numerator p q r e f g*(numerator p q r e f g-denominator p q r)) :
    let N := p^e*q^f*r^g
    let b := a (p^e)*a (q^f)*a (r^g)
    N^2=k*b*(b-1)+1 ∧ N≤2^8372 := by
  let N := p^e*q^f*r^g
  let b := a (p^e)*a (q^f)*a (r^g)
  let v := component p e po he
  let w := component q f (by omega) hf
  let z := component r g (by omega) hg
  have nn : 0<N := mul_pos (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (pow_pos hr.pos _)
  have bp : 0<b := mul_pos (mul_pos (count_pos hp po) (count_pos hq (by omega))) (count_pos hr (by omega))
  have dp : 0<denominator p q r := by unfold denominator; positivity
  have mulEq : numerator p q r e f g = denominator p q r*b := by
    unfold numerator denominator b
    rw [←local_count hp po,←local_count hq (by omega : 3≤q),←local_count hr (by omega : 3≤r)]
    ring
  have E := restore_equation dp nn bp mulEq eqn
  have ratio : v.ratio*w.ratio*z.ratio*(N:ℕ)=8*(b:ℚ) := by
    have P := ratio_count hp po he
    have Q := ratio_count hq (by omega : 3≤q) hf
    have R := ratio_count hr (by omega : 3≤r) hg
    change v.ratio*_=_ at P
    change w.ratio*_=_ at Q
    change z.ratio*_=_ at R
    dsimp only [N,b]
    push_cast at *
    calc
      _ = (v.ratio*p^e)*(w.ratio*q^f)*(z.ratio*r^g) := by ring
      _ = _ := by rw [P,Q,R]; ring
  exact ⟨E,six_scale_bound v w z kl ku ns bp E ratio⟩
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

theorem list_repeated (l : List PrimePower) (rep : ∀ v∈l,v.e≠1) :
    2^l.length*productA l≤productN l := by
  induction l with
  | nil => simp [productN,productA]
  | cons v l ih =>
    have tail := ih (fun x h => rep x (by simp [h]))
    have head := v.repeat_upper (rep v (by simp))
    simp only [List.length_cons,pow_succ]
    change _*(v.count*productA l)≤v.value*productN l
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul head tail

def inverseHit (B n b i j : ℕ) : Bool :=
  let d := n+i-2*b
  let s := 2*b-j
  let p := s/d
  decide (0<d ∧ B<p ∧ s%d=0 ∧ n%p=0)

private theorem inverse_hit {B n b p i j : ℕ} (bp : B<p) (jp : j<2*b)
    (dvd : p∣n) (eqn : p*(n+i)+j=2*b*(p+1)) : inverseHit B n b i j=true := by
  have pos : 2*b<n+i := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_left p h,eqn,jp]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le pos.le
  have e : 2*b-j=p*d := by
    have t : 2*b=p*d+j := by nlinarith only [eqn,congrArg (fun t => p*t) hd]
    omega
  have dp : 0<d := by omega
  have sub : n+i-2*b=d := by omega
  simp [inverseHit,sub,e,Nat.mul_div_cancel _ dp,dp,bp,Nat.mod_eq_zero_of_dvd dvd]

theorem last_hit {B : ℕ} (v : PrimePower) (lo : B<v.p) :
    inverseHit B v.value v.count 1 2 || inverseHit B v.value v.count 2 1 = true := by
  have eqn := v.eqn
  have vp := v.value_ge
  have low := v.lower
  have vd : v.p∣v.value := dvd_pow_self v.p v.ep.ne'
  have big : 1<v.count := by
    by_contra! small
    have ub := Nat.mul_le_mul_left (2*(v.p+1)) small
    have sm := Nat.mul_le_mul_left v.p vp
    have cube := Nat.mul_le_mul_right v.p low
    have corr : 2≤correction v.p v.e := by unfold correction; split <;> omega
    nlinarith only [eqn,ub,sm,cube,corr,low]
  by_cases h : Even v.e
  · simp only [correction,ite_eq_left h] at eqn
    have hit := inverse_hit (i:=1) (j:=2) lo (by omega : 2<2*v.count) vd (by nlinarith only [eqn])
    simp [hit]
  · simp only [correction,ite_eq_right h] at eqn
    have hit := inverse_hit (i:=2) (j:=1) lo (by omega : 1<2*v.count) vd (by nlinarith only [eqn])
    simp [hit]
end OrdowskiThree

namespace OrdowskiThree

private def wheel : ℕ := 15161806181366890704755537519628428221282838501257142250824360639698299050776571382489681778825684381429314058890905101687022024744606800532531764952734582389201393752832486383043169059475949454418063248428056646723694341952991408637386677631205400831455008554143754794994126167401137152222379676492247471515691285702536834646805381995650206229354446213284302569283840180834930263739794772017863585682362821412785936104792844891075228278568320000
set_option maxHeartbeats 2000000 in
private theorem wheel_table (t : Fin 16) : ∀ j : Fin 64, wheel%(64*t.val+j.val+1)=0 := by
  fin_cases t <;> as_aux_lemma => decide +kernel

private theorem wheel_multiple {d : ℕ} (hd : 0<d) (bound : d≤1024) : d∣wheel := by
  have h := wheel_table ⟨(d-1)/64,by omega⟩ ⟨(d-1)%64,by omega⟩
  change wheel%(64*((d-1)/64)+(d-1)%64+1)=0 at h
  rw [show 64*((d-1)/64)+(d-1)%64+1=d by omega] at h
  exact Nat.dvd_of_mod_eq_zero h

private def walkDiv (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1025
  | fuel+1, d => if n<d*d then min n 1025 else if n%d=0 then d else walkDiv n fuel (d+1)

private theorem walk_spec {n : ℕ} (pos : 0<n) (fuel d : ℕ)
    (lo : 2≤d) (hi : d≤n.minFac) (endAt : d+fuel=1025) :
    walkDiv n fuel d = min n.minFac 1025 := by
  induction fuel generalizing d with
  | zero => simp [walkDiv]; omega
  | succ fuel ih =>
    rw [walkDiv]
    split
    · rename_i bound
      have prime : n.Prime := by
        by_contra composite
        have h := Nat.minFac_sq_le_self pos composite
        have h' := Nat.pow_le_pow_left hi 2
        nlinarith only [bound,h,h']
      rw [prime.minFac_eq]
    · split
      · rename_i h
        have := Nat.minFac_le_of_dvd lo (Nat.dvd_of_mod_eq_zero h)
        omega
      · rename_i h
        exact ih _ (by omega) (by
          by_contra! bad
          have : d=n.minFac := by omega
          exact h (this ▸ Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))) (by omega)

def smallFactor (n : ℕ) : ℕ :=
  let g := n.gcd wheel
  if g=1 then 1025 else walkDiv g 1023 2

theorem small_spec {n p : ℕ} (lo : 2≤p) (dv : p∣n)
    (least : ∀ d, 2≤d → d∣n → p≤d) : smallFactor n = min p 1025 := by
  rw [smallFactor]
  split
  · rename_i one
    by_contra! bad
    have small : p≤1024 := by omega
    have shared := Nat.dvd_gcd dv (wheel_multiple (by omega : 0<p) small)
    rw [one] at shared
    have := Nat.le_of_dvd (by decide : 0<1) shared
    omega
  · rename_i hn
    have gp := Nat.minFac_prime hn
    have pp := least _ gp.two_le ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n wheel))
    rw [walk_spec (Nat.gcd_pos_of_pos_right _ (by decide : 0<wheel)) 1023 2 (by decide) gp.two_le (by decide)]
    by_cases small : p≤1024
    · have h := Nat.minFac_le_of_dvd lo (Nat.dvd_gcd dv (wheel_multiple (by omega : 0<p) small))
      omega
    · omega

end OrdowskiThree

namespace OrdowskiThree

def strip (p : ℕ) : ℕ → ℕ → ℕ×ℕ
  | 0,n => (0,n)
  | f+1,n => if n%p=0 then
      let z := strip p f (n/p)
      (z.1+1,z.2)
    else (0,n)

def tailCheck (t n b : ℕ) (used : Bool) : Bool :=
  if n<1025^t then true
  else if t=1 then !(inverseHit 1024 n b 1 2 || inverseHit 1024 n b 2 1)
  else decide (2^t*b*1025^t<n*1024^t ∨ n*1025^t<2^t*b*1024^t ∨ (used=true ∧ n<2^t*b))

def scan : ℕ → ℕ → ℕ → Bool → Bool
  | 0,n,b,_ => decide (n≠1 ∨ b≠1)
  | t+1,n,b,used =>
    let p := smallFactor n
    if 1024<p then tailCheck (t+1) n b used
    else
      let z := strip p n n
      let c := (p*(n/z.2)+(if z.1%2=0 then p+2 else 2*p+1))/(2*(p+1))
      if b%c≠0 then true else scan t z.2 (b/c) (used || z.1==1)

def screen (n b : ℕ) : Bool := if n<60 then true else scan 3 n b false

end OrdowskiThree

namespace OrdowskiThree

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

private theorem positive_prod (l : List PrimePower) : 0<productN l := by
  induction l with
  | nil => simp [productN]
  | cons v l ih => exact Nat.mul_pos v.pos ih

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

private theorem small_head (v : PrimePower) (l : List PrimePower) (ord : ∀ w∈l, v.p<w.p) :
    smallFactor (productN (v::l)) = min v.p 1025 := by
  have least (t : ℕ) (ht : t.Prime) (dv : t∣productN (v::l)) : v.p≤t := by
    obtain ⟨w,mem,rfl⟩ := prime_source ht _ dv
    rcases List.mem_cons.mp mem with rfl|hm
    · exact le_rfl
    · exact (ord _ hm).le
  exact small_spec v.prime.two_le
    ((dvd_pow_self v.p v.ep.ne').trans (dvd_mul_right v.value (productN l)))
    (fun d lo dv => (least d.minFac (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd _).trans dv)).trans
      (Nat.minFac_le (by omega)))

private theorem tail_sound (v : PrimePower) (l : List PrimePower) (used : Bool)
    (lo : 1024<v.p) (ord : ∀ w∈l,v.p<w.p)
    (rep : used=true → ∀ w∈v::l,w.e≠1) :
    tailCheck (v::l).length (productN (v::l)) (productA (v::l)) used = false := by
  have lower : ∀ w∈v::l,1025≤w.p := by
    intro w h
    rcases List.mem_cons.mp h with rfl|mem
    · omega
    · have := ord w mem; omega
  have bounds := list_bounds (B:=1024) (v::l) (fun w h => (lower w h).trans' (by decide))
  have lb := (list_bounds (v::l) lower).2.2
  have allRep (h : used=true) := list_repeated (v::l) (rep h)
  rw [tailCheck,ite_eq_right (not_lt_of_ge lb)]
  split
  · rename_i one
    have len : l.length+1=1 := one
    have nil : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simpa [productA,productN] using congrArg Bool.not (last_hit v lo)
  · simp only [decide_eq_false_iff_not]
    intro bad
    rcases bad with h|h|⟨u,h⟩
    · exact (not_lt_of_ge bounds.1) (by simpa [mul_comm,mul_left_comm,mul_assoc] using h)
    · exact (not_lt_of_ge bounds.2.1) h
    · exact (not_lt_of_ge (allRep u)) h

theorem scan_sound (l : List PrimePower) (used : Bool)
    (ord : l.Pairwise (fun v w => v.p<w.p)) (one : l.Pairwise (fun v w => v.e≠1 ∨ w.e≠1))
    (rep : used=true → ∀ w∈l,w.e≠1) :
    scan l.length (productN l) (productA l) used=false := by
  induction l generalizing used with
  | nil => simp [scan,productN,productA]
  | cons v l ih =>
    obtain ⟨ord1,ord2⟩ := List.pairwise_cons.mp ord
    obtain ⟨one1,one2⟩ := List.pairwise_cons.mp one
    have spec := small_head v l ord1
    rw [List.length_cons,scan,spec]
    by_cases sm : v.p≤1024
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
      have val : productN (v::l)/productN l=v.value :=
        Nat.mul_div_cancel _ (positive_prod l)
      have ev : v.e%2=0 ↔ Even v.e := Nat.even_iff.symm
      have count : (v.p*v.value+(if v.e%2=0 then v.p+2 else 2*v.p+1))/(2*(v.p+1))=v.count := by
        simp only [ev]
        rw [←show 2*(v.p+1)*v.count=v.p*v.value+(if Even v.e then v.p+2 else 2*v.p+1) from v.eqn]
        exact Nat.mul_div_cancel_left _ (by positivity)
      rw [val,count]
      change (if v.count*productA l%v.count≠0 then _ else _) = _
      rw [ite_eq_right (by simp),show productA (v::l)/v.count=productA l from Nat.mul_div_cancel_left _ v.nonempty]
      apply ih _ ord2 one2
      intro h w hw
      by_cases u : used=true
      · exact rep u w (List.mem_cons_of_mem _ hw)
      · have ve : v.e=1 := by simpa [u] using h
        exact (one1 w hw).resolve_left (by simpa using ve)
    · rw [min_eq_right (by omega),ite_eq_left (by decide)]
      exact tail_sound v l used (by omega) ord1 rep

end OrdowskiThree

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

namespace OrdowskiThree

def orbitLimit : ℕ := 2^8373

def step (k u v : ℕ) (z : ℕ×ℕ) : ℕ×ℕ :=
  (u*z.1+k*v*z.2,v*z.1+u*z.2)

def point (_k : ℕ) (z : ℕ×ℕ) : Bool :=
  if z.1%4=2 ∧ z.2%2=1 then screen (z.1/2) ((z.2+1)/2) else true

def AllGood (k u v : ℕ) (z : ℕ×ℕ) : Prop :=
  ∀ j : ℕ, ((step k u v)^[j] z).2≤orbitLimit → point k ((step k u v)^[j] z)=true

theorem good_next {k u v : ℕ} {z : ℕ×ℕ} (good : AllGood k u v z) : AllGood k u v (step k u v z) := by
  intro j
  simpa only [Function.iterate_succ_apply] using good (j+1)
end OrdowskiThree

namespace OrdowskiThree
structure Packet where
  u : ℕ
  v : ℕ
  rays : List (ℕ×ℕ)
  seeds : List (ℕ×ℕ)
end OrdowskiThree

namespace OrdowskiThree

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
  decide (orbitLimit<(leap k 14 u v (blocks*width) z).2)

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
  change orbitLimit<(leap k 14 u v (blocks*width) z).2 at big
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
    {X Y : ℕ} (hx : 0<X) (hy : 0<Y) (size : Y≤orbitLimit) (eqn : X^2+k=k*Y^2+4) :
    point k (X,Y)=true := by
  obtain ⟨hu,hv,unit⟩ := good
  have starts (x y : ℕ) (px : 0<x) (py : 0<y) (sm : y≤c.u) (eq : x^2+k=k*y^2+4) :
      AllGood k c.u c.v (x,y) := by
    apply seeds
    exact List.contains_iff_mem.mp (OrdowskiFour.bands_sound hk px sm eq c.rays k.sqrt 1 py covers)
  exact (OrdowskiFour.pell_induction hk hu hv unit (fun x y => AllGood k c.u c.v (x,y)) starts
    (fun _ _ h => good_next h) X Y hx hy eqn) 0 size

def NoPoint (k : ℕ) : Prop := ∀ X Y : ℕ, 0<X → 0<Y → Y≤orbitLimit →
  X^2+k=k*Y^2+4 → point k (X,Y)=true
end OrdowskiThree

open OeisA224
namespace OrdowskiThree

theorem finish (complete : ∀ k, 25<k → k<214 → IsSquare k ∨ NoPoint k) :
    ManyRepeated := by
  intro p q r e f g k hp hq hr po pq qr he hf hg shape kl ku ns
  change (denominator p q r)^2*((p^e*q^f*r^g)^2-1) ≠ k*numerator p q r e f g*(numerator p q r e f g-denominator p q r)
  intro eqn
  have qo : 3≤q := by omega
  have ro : 3≤r := by omega
  let v : PrimePower := ⟨p,e,hp,po,he⟩
  let w : PrimePower := ⟨q,f,hq,qo,hf⟩
  let z : PrimePower := ⟨r,g,hr,ro,hg⟩
  let N := p^e*q^f*r^g
  let b := a (p^e)*a (q^f)*a (r^g)
  obtain ⟨eqn',bound⟩ := bounded_equation hp hq hr po pq qr he hf hg kl ku ns eqn
  change N^2=k*b*(b-1)+1 at eqn'
  change N≤2^8372 at bound
  have bp : 0<b := mul_pos (mul_pos v.nonempty w.nonempty) z.nonempty
  have big : 60≤N := Nat.mul_le_mul (Nat.mul_le_mul (po.trans v.value_ge)
    ((show 4≤q by omega).trans w.value_ge)) ((show 5≤r by omega).trans z.value_ge)
  have hbn : b≤N := by
    by_contra! small
    have lhs := Nat.pow_le_pow_left (show N≤b-1 by omega) 2
    have rhs := Nat.mul_le_mul (show b-1≤b by omega) (le_refl (b-1))
    have kk := Nat.le_mul_of_pos_left (b*(b-1)) (by omega : 0<k)
    nlinarith only [lhs,rhs,kk,eqn']
  have ymax : 2*b-1≤orbitLimit := by
    exact (show 2*b-1≤2*N from (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hbn)).trans
      ((Nat.mul_le_mul_left 2 bound).trans_eq (pow_succ' (2:ℕ) 8372).symm)
  have norm : (2*N)^2+k=k*(2*b-1)^2+4 := by
    zify [show 1≤b by omega,show 1≤2*b by omega] at eqn' ⊢
    linear_combination 4*eqn'
  obtain sq|points := complete k kl ku
  · exact ns sq
  have hit := points (2*N) (2*b-1) (by omega) (by omega) ymax norm
  have oddN : Odd N := (((hp.odd_of_ne_two (by omega)).pow (n:=e)).mul
    ((hq.odd_of_ne_two (by omega)).pow (n:=f))).mul ((hr.odd_of_ne_two (by omega)).pow (n:=g))
  have parity : 2*N%4=2 := by obtain ⟨x,hx⟩ := oddN; omega
  have yp : (2*b-1)%2=1 := by omega
  have res : screen N b=true := by
    simpa [point,parity,yp,show 2*b-1+1=2*b by omega] using hit
  have ord : [v,w,z].Pairwise (fun a b => a.p<b.p) := by
    simp [v,w,z,pq,qr,pq.trans qr]
  have one : [v,w,z].Pairwise (fun a b => a.e≠1 ∨ b.e≠1) := by
    simp [v,w,z]
    grind
  have sound := scan_sound [v,w,z] false ord one (by simp)
  have NN : productN [v,w,z]=N := by simp [productN,PrimePower.value,v,w,z,N,mul_assoc]
  have BB : productA [v,w,z]=b := by simp [productA,PrimePower.count,PrimePower.value,v,w,z,b,mul_assoc]
  rw [NN,BB] at sound
  rw [screen,ite_eq_right (not_lt_of_ge big)] at res
  change scan 3 N b false=false at sound
  rw [sound] at res
  exact Bool.false_ne_true res
end OrdowskiThree


#print axioms OrdowskiThree.finish
#print axioms OrdowskiThree.bounded_equation
#print axioms OrdowskiThree.packet_blocks
end Ordowski224.R3Ext
