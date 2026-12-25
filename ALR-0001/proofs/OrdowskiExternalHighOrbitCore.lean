/-
Apache License 2.0, source from Left to Solve contributors and @ECqwq, with Codex.
Original PR: https://github.com/lefttosolve2/open-math-agents/pull/260607
Pinned source: 02513339b72352ae008b1efbda07abc647469c0a; SHA256 4b992e0f074f04b8dc7e0550452971e601ac5fce2914ba4a7721c765b8c33faa.
Retain original credits. Adapted only module imports, outer namespace,
unused small-prime/mod assumptions in the final target, module boundaries,
and Lean 4.36 deprecated if-lemma names/non-mathematical lint options.
The proof terms/certificate data are preserved.
-/
import OrdowskiExternalHighHeight

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace OrdowskiExternalHigh
open OeisA224

namespace OrdowskiFour

theorem predecessor_int {k u v X Y : ℤ} (hk : 4<k) (hu : 2≤u) (hv : 0<v)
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

namespace OrdowskiHighSeeds

theorem det_bound {P Q H k X Y D : ℤ} (hp : 0<P) (hq : 0<Q)
    (hk : 4<k) (hx : 0<X) (low : Q≤Y) (high : Y<H)
    (norm : D=P^2-k*Q^2) (eqn : X^2-k*Y^2=4-k)
    (approx : |D| * H ≤ 4*P) (scale : (k-4)*Q ≤ 36*P) : |P*Y-Q*X| ≤ 40 := by
  have yp : 0<Y := by omega
  have id : (P*Y-Q*X)*(P*Y+Q*X)=D*Y^2+(k-4)*Q^2 := by
    rw [norm]
    nlinarith only [congrArg (fun z => Q^2*z) eqn]
  have den : 0<P*Y+Q*X := by positivity
  have d1 := (mul_le_mul_of_nonneg_left high.le (abs_nonneg D)).trans approx
  have d2 := mul_le_mul_of_nonneg_right d1 yp.le
  have s1 := mul_le_mul scale low hq.le (show 0≤36*P by positivity)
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
  decide (0<P ∧ 0<Q ∧ D≠0 ∧ |D| * H≤4*P ∧ (k-4)*Q≤36*P) &&
    (List.range 81).all (fun i => detCheck test k P Q H u D ((i:ℤ)-40))

theorem band_sound {test : ℕ → ℕ → Bool} {k u P Q H X Y : ℤ}
    (ok : band test k u P Q H = true) (hk : 4<k) (hx : 0<X) (low : Q≤Y)
    (high : Y<H) (bound : Y≤u) (eqn : X^2-k*Y^2=4-k) : test X.toNat Y.toNat = true := by
  let D := P^2-k*Q^2
  let w := P*Y-Q*X
  let t := P*X-k*Q*Y
  obtain ⟨bounds,scanned⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hp,hq,dnz,near,scale⟩ := of_decide_eq_true bounds
  have wb : |w| ≤ 40 := det_bound hp hq hk hx low high (D:=D) rfl eqn near scale
  have norm : t^2=k*w^2-(k-4)*D := by
    dsimp [t,w,D]
    nlinarith only [congrArg (fun z => (P^2-k*Q^2)*z) eqn]
  have ex : P*t+k*Q*w=D*X := by dsimp [t,w,D]; ring
  have ey : Q*t+P*w=D*Y := by dsimp [t,w,D]; ring
  let i := (w+40).toNat
  have h := abs_le.mp wb
  have ei : (i:ℤ)-40=w := by dsimp [i]; omega
  have ci : i<81 := by dsimp [i]; omega
  have localCheck := List.all_eq_true.mp scanned i (List.mem_range.mpr ci)
  change detCheck test k P Q H u D ((i:ℤ)-40)=true at localCheck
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

end OrdowskiHighSeeds

namespace OrdowskiHighOrbit
open OrdowskiMixed

def orbitLimit (k : ℕ) : ℕ := 2^(OrdowskiHigh.height k+1)

def step (k u v : ℕ) (z : ℕ×ℕ) : ℕ×ℕ :=
  (u*z.1+k*v*z.2,v*z.1+u*z.2)

def point (_k : ℕ) (z : ℕ×ℕ) : Bool :=
  if z.1%4=2 ∧ z.2%2=1 ∧ 1023≤z.2 then screen (z.1/2) ((z.2+1)/2) else true

def AllGood (k u v : ℕ) (z : ℕ×ℕ) : Prop :=
  ∀ j : ℕ, ((step k u v)^[j] z).2≤orbitLimit k → point k ((step k u v)^[j] z)=true

theorem good_next {k u v : ℕ} {z : ℕ×ℕ} (good : AllGood k u v z) : AllGood k u v (step k u v z) := by
  intro j
  simpa only [Function.iterate_succ_apply] using good (j+1)
end OrdowskiHighOrbit

namespace OrdowskiHighOrbit
open OrdowskiMixed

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

theorem double_step (k u v : ℕ) :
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
  | f+1,x,y => (if x%4=2 ∧ y%2=1 ∧ 1023≤y then screen (x/2) ((y+1)/2) else true) &&
      window k u v f (u*x+k*v*y) (v*x+u*y)

theorem window_ok {k u v : ℕ} (f : ℕ) (z : ℕ×ℕ) (ok : window k u v f z.1 z.2=true)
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
    (covers : OrdowskiHighSeeds.bands (fun x y => c.seeds.contains (x,y)) k c.u c.rays k.sqrt 1=true)
    (seeds : ∀ z∈c.seeds,AllGood k c.u c.v z)
    {X Y : ℕ} (hx : 0<X) (hy : 0<Y) (size : Y≤orbitLimit k) (eqn : X^2+k=k*Y^2+4) :
    point k (X,Y)=true := by
  obtain ⟨hu,hv,unit⟩ := good
  have starts (x y : ℕ) (px : 0<x) (py : 0<y) (sm : y≤c.u) (eq : x^2+k=k*y^2+4) :
      AllGood k c.u c.v (x,y) := by
    apply seeds
    exact List.contains_iff_mem.mp (OrdowskiHighSeeds.bands_sound hk px sm eq c.rays k.sqrt 1 py covers)
  exact (OrdowskiFour.pell_induction hk hu hv unit (fun x y => AllGood k c.u c.v (x,y)) starts
    (fun _ _ h => good_next h) X Y hx hy eqn) 0 size

def NoPoint (k : ℕ) : Prop := ∀ X Y : ℕ, 0<X → 0<Y → Y≤orbitLimit k →
  X^2+k=k*Y^2+4 → point k (X,Y)=true
end OrdowskiHighOrbit

/-! Check all the bounded orbit blocks in one packet. -/
namespace OrdowskiHighOrbit

theorem packed {k width : ℕ} (c : Packet) (counts : List ℕ) (wp : 0<width) (hk : 4<k)
    (unit : 2≤c.u ∧ 0<c.v ∧ c.u^2=k*c.v^2+1)
    (coverage : OrdowskiHighSeeds.bands (fun x y => c.seeds.contains (x,y)) k c.u c.rays k.sqrt 1=true)
    (ends : ∀ i : Fin c.seeds.length, (counts[i.val]?.getD 0)*width<2^14 ∧
      pastEnd k c.u c.v width (counts[i.val]?.getD 0) c.seeds[i.val]=true)
    (test : ∀ i : Fin c.seeds.length, ∀ j : Fin (counts[i.val]?.getD 0),
      blockAt k c.u c.v width j.val c.seeds[i.val]=true) : NoPoint k := by
  intro X Y hx hy size norm
  apply packet_blocks c hk unit coverage _ hx hy size norm
  intro z mem
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
  subst z
  let a : Fin c.seeds.length := ⟨i,hi⟩
  exact block_cover (by omega) wp (ends a).1 (ends a).2 (test a)
end OrdowskiHighOrbit

end OrdowskiExternalHigh
