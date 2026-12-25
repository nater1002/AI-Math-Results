/-
Apache License 2.0, source from Left to Solve contributors and @ECqwq, with Codex.
Original PR: https://github.com/lefttosolve2/open-math-agents/pull/260607
Pinned source: 02513339b72352ae008b1efbda07abc647469c0a; SHA256 4b992e0f074f04b8dc7e0550452971e601ac5fce2914ba4a7721c765b8c33faa.
Retain original credits. Adapted only module imports, outer namespace,
unused small-prime/mod assumptions in the final target, module boundaries,
and Lean 4.36 deprecated if-lemma names/non-mathematical lint options.
The proof terms/certificate data are preserved.
-/
import OrdowskiExternalHighArithmetic

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace OrdowskiExternalHigh
open OeisA224

namespace OrdowskiHigh
open OrdowskiThree OrdowskiMixed OrdowskiFamily

theorem local_lower (v : PrimePower) : v.p+1≤2*v.count := by
  have eqn := v.eqn
  have low := v.lower
  by_cases h : v.e=1
  · have val : v.value=v.p := by simp [PrimePower.value,h]
    simp only [val,correction,h,show ¬Even (1:ℕ) by decide,ite_false] at eqn
    apply Nat.le_of_mul_le_mul_left (c:=v.p+1) _ (by omega)
    nlinarith only [eqn]
  · have sq : v.p^2≤v.value := Nat.pow_le_pow_right v.prime.pos (by have := v.ep; omega)
    have cor : v.p+2≤correction v.p v.e := by unfold correction; split <;> omega
    apply Nat.le_of_mul_le_mul_left (c:=v.p+1) _ (by omega)
    nlinarith only [eqn,cor,Nat.mul_le_mul_left v.p sq,Nat.mul_le_mul_right (v.p^2) low,
      Nat.mul_le_mul_right v.p low,low]

theorem local_repeated_lower (v : PrimePower) (h : v.e≠1) : v.p+1≤v.count := by
  have eqn := v.eqn
  have low := v.lower
  have sq : v.p^2≤v.value := Nat.pow_le_pow_right v.prime.pos (by have := v.ep; omega)
  have cor : v.p+2≤correction v.p v.e := by unfold correction; split <;> omega
  apply Nat.le_of_mul_le_mul_left (c:=2*(v.p+1)) _ (by omega)
  nlinarith only [eqn,cor,Nat.mul_le_mul_left v.p sq,Nat.mul_le_mul_right (v.p*(v.p+1)) low]

theorem count_single (v : PrimePower) (h : v.e=1) : 2*v.count=v.p+1 := by
  have eqn := v.eqn
  have val : v.value=v.p := by simp [PrimePower.value,h]
  simp only [val,correction,h,show ¬Even (1:ℕ) by decide,ite_false] at eqn
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos v.p)
  nlinarith only [eqn]

theorem ordered_bounds (v w x y : PrimePower) (vw : v.p<w.p) (wx : w.p<x.p) (xy : x.p<y.p) :
    3≤v.p ∧ 5≤w.p ∧ 7≤x.p ∧ 11≤y.p := by
  have state (z : PrimePower) : z.p%2=1 := Nat.odd_iff.mp (z.prime.odd_of_ne_two (by have := z.lower; omega))
  have a := state v
  have b := state w
  have c := state x
  have d := state y
  have nine : y.p≠9 := fun e => (by decide : ¬Nat.Prime 9) (e ▸ y.prime)
  have := v.lower
  omega

theorem high_forces_repeat (v w x y : PrimePower) {k : ℕ} (high : 256≤k)
    (E : (v.value*w.value*x.value*y.value)^2=k*(v.count*w.count*x.count*y.count)*
      (v.count*w.count*x.count*y.count-1)+1) : v.e≠1 ∨ w.e≠1 ∨ x.e≠1 ∨ y.e≠1 := by
  by_contra! h
  obtain ⟨hv,hw,hx,hy⟩ := h
  let b := v.count*w.count*x.count*y.count
  have eqn : 16*b=(v.p+1)*(w.p+1)*(x.p+1)*(y.p+1) := by
    have mul := congrArg₂ (·*·) (congrArg₂ (·*·) (congrArg₂ (·*·) (count_single v hv) (count_single w hw))
      (count_single x hx)) (count_single y hy)
    dsimp only [b]
    nlinarith only [mul]
  have bound : v.p*w.p*x.p*y.p≤16*(b-1) := by
    have bp : 0<b := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos v.nonempty w.nonempty) x.nonempty) y.nonempty
    have pred : b-1+1=b := Nat.sub_add_cancel bp
    have lows := Nat.mul_le_mul (Nat.mul_le_mul v.lower w.lower) x.lower
    nlinarith only [eqn,congrArg (fun z : ℕ => 16*z) pred,lows,Nat.zero_le (w.p*x.p*y.p),
      Nat.zero_le (v.p*x.p*y.p),Nat.zero_le (v.p*w.p*y.p),Nat.zero_le (v.p*w.p),
      Nat.zero_le (v.p*x.p),Nat.zero_le (v.p*y.p),Nat.zero_le (w.p*x.p),Nat.zero_le (w.p*y.p),Nat.zero_le (x.p*y.p)]
  simp only [PrimePower.value,hv,hw,hx,hy,pow_one] at E
  change (v.p*w.p*x.p*y.p)^2=k*b*(b-1)+1 at E
  have sq := Nat.pow_le_pow_left bound 2
  have prod := Nat.mul_le_mul high (Nat.mul_le_mul (Nat.sub_le b 1) (le_rfl (a:=b-1)))
  nlinarith only [sq,prod,E]

theorem high_bounds (v w x y : PrimePower) (vw : v.p<w.p) (wx : w.p<x.p) (xy : x.p<y.p)
    {k : ℕ} (high : 256≤k)
    (E : (v.value*w.value*x.value*y.value)^2=k*(v.count*w.count*x.count*y.count)*
      (v.count*w.count*x.count*y.count-1)+1) :
    256≤v.count*w.count*x.count*y.count ∧ k<1024 := by
  obtain ⟨vl,wl,xl,yl⟩ := ordered_bounds v w x y vw wx xy
  have vl' := local_lower v
  have wl' := local_lower w
  have xl' := local_lower x
  have yl' := local_lower y
  have vc : 2≤v.count := by omega
  have wc : 3≤w.count := by omega
  have xc : 4≤x.count := by omega
  have yc : 6≤y.count := by omega
  have helper {a b c d : ℕ} (A : a≤v.count) (B : b≤w.count) (C : c≤x.count) (D : d≤y.count) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul A B) C) D
  have repeated := high_forces_repeat v w x y high E
  let N := v.value*w.value*x.value*y.value
  let b := v.count*w.count*x.count*y.count
  have big : 288≤b := by
    rcases repeated with h|h|h|h
    · have := local_repeated_lower v h; exact helper (by omega : 4≤v.count) wc xc yc
    · have := local_repeated_lower w h; exact helper vc (by omega : 6≤w.count) xc yc
    · have := local_repeated_lower x h; exact helper vc wc (by omega : 8≤x.count) yc
    · have := local_repeated_lower y h; exact helper vc wc xc (by omega : 12≤y.count)
  have rat : 1155*N≤36864*b := by
    have prod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (v.ratio_bounds vl).1 (w.ratio_bounds wl).1)
      (x.ratio_bounds xl).1) (y.ratio_bounds yl).1
    dsimp only [N,b]
    nlinarith only [prod]
  refine ⟨by change 256≤b; omega,?_⟩
  by_contra! bad
  change N^2=k*b*(b-1)+1 at E
  have pos : 0<b := by omega
  have pred : b-1+1=b := Nat.sub_add_cancel pos
  have kbig := Nat.mul_le_mul_right (b*(b-1)) bad
  nlinarith only [Nat.pow_le_pow_left rat 2,kbig,E,congrArg (fun t : ℕ => b*t) pred,Nat.mul_le_mul_right b big,pos]
end OrdowskiHigh

namespace OrdowskiHigh

/-- Necessary congruences for an odd prime to divide a possible modulus. -/
def allowed (k p : ℕ) : Bool :=
  decide (3≤p ∧ p.Prime ∧ k%p≠0 ∧ ((k-4)%p≠0 ∨ (k-4)%(p^2)=0)) &&
    (List.range p).any (fun t => t^2%p=k*(k-4)%p)

theorem prime_allowed {n b k p : ℕ} (pr : p.Prime) (lo : 3≤p) (dv : p∣n) (hk : 4≤k)
    (bp : 0<b) (E : n^2=k*b*(b-1)+1) : allowed k p=true := by
  have no : ¬p∣k := by
    intro d
    have all : p∣k*b*(b-1)+1 := E ▸ (dv.trans (dvd_pow_self n (by decide : 2≠0)))
    have rest : p∣k*b*(b-1) := (d.trans (dvd_mul_right k b)).trans (dvd_mul_right (k*b) (b-1))
    exact pr.not_dvd_one ((Nat.dvd_add_iff_right rest).mpr all)
  let t := k*(2*b-1)
  have identity : t^2=k*(k-4)+k*(2*n)^2 := by
    dsimp only [t]
    zify [hk,show 1≤b by omega,show 1≤2*b by omega] at E ⊢
    linear_combination (-4*(k:ℤ))*E
  have pd : p^2∣k*(2*n)^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right dv 2) 2) k
  have eqMod : t^2%(p^2)=k*(k-4)%(p^2) := by rw [identity,Nat.add_mod,Nat.mod_eq_zero_of_dvd pd]; simp
  have eqp : t^2%p=k*(k-4)%p := (show t^2 ≡ k*(k-4) [MOD p^2] from eqMod).of_dvd (dvd_pow_self p (by decide : 2≠0))
  have lift : p∣k-4 → p^2∣k-4 := by
    intro d
    have dt : p∣t^2 := Nat.dvd_of_mod_eq_zero (eqp.trans (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d k)))
    have pt := pr.dvd_of_dvd_pow dt
    have share := Nat.dvd_of_mod_eq_zero (eqMod.symm.trans (Nat.mod_eq_zero_of_dvd (pow_dvd_pow_of_dvd pt 2)))
    exact ((pr.coprime_iff_not_dvd.mpr no).pow_left 2).dvd_of_dvd_mul_left share
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨lo,pr,(fun e => no (Nat.dvd_of_mod_eq_zero e)),?_⟩,?_⟩
  · by_cases d : p∣k-4
    · exact Or.inr (Nat.mod_eq_zero_of_dvd (lift d))
    · exact Or.inl (fun e => d (Nat.dvd_of_mod_eq_zero e))
  · apply List.any_eq_true.mpr
    refine ⟨t%p,List.mem_range.mpr (Nat.mod_lt _ pr.pos),?_⟩
    apply decide_eq_true
    exact (Nat.pow_mod t 2 p).symm.trans eqp

def nextAux (k : ℕ) : ℕ → ℕ → ℕ
  | 0,a => a
  | f+1,a => if allowed k a then a else nextAux k f (a+1)

def nextBase (k start : ℕ) : ℕ := min 65 (nextAux k (65-start) start)

theorem next_le {k p : ℕ} (ok : allowed k p=true) {a : ℕ} (le : a≤p) : nextBase k a≤p := by
  have go (f a : ℕ) (h : a≤p) : nextAux k f a≤p := by
    induction f generalizing a with
    | zero => exact h
    | succ f ih =>
      rw [nextAux]
      split
      · exact h
      · rename_i bad
        apply ih
        have : a≠p := by rintro rfl; contradiction
        omega
  exact (Nat.min_le_right _ _).trans (go _ _ le)

def floorList (k : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,s => let v := nextBase k s; v::floorList k n (v+1)

open OrdowskiThree
theorem floor_le (k : ℕ) (l : List PrimePower) (s : ℕ)
    (ok : ∀ v∈l, allowed k v.p=true) (sorted : l.Pairwise (fun v w => v.p<w.p))
    (lo : ∀ v∈l,s≤v.p) :
    List.Forall₂ (fun x (v : PrimePower) => x≤v.p) (floorList k l.length s) l := by
  induction l generalizing s with
  | nil => exact .nil
  | cons v l ih =>
    have ord := List.pairwise_cons.mp sorted
    have head := next_le (ok v (by simp)) (lo v (by simp))
    refine .cons head (ih _ (fun z h => ok z (List.mem_cons_of_mem _ h)) ord.2 ?_)
    intro z h
    have := ord.1 z h
    omega
end OrdowskiHigh

/-! Bounds for the ordered repeated prime divisors of a possible solution. -/
namespace OrdowskiHigh
open OrdowskiThree OrdowskiMixed

def repeated (l : List PrimePower) := l.filter (fun v => v.e≠1)
def numerator (L : List ℕ) := (L.map (·+1)).prod
def feasible (k : ℕ) (L : List ℕ) : Prop := 511*k*L.prod^2<512*256*(numerator L)^2
instance (k L) : Decidable (feasible k L) := by unfold feasible; infer_instance

theorem lower_ratio (l : List PrimePower) (L : List ℕ)
    (h : List.Forall₂ (fun t (v : PrimePower) => t≤v.p) L (repeated l)) :
    L.prod*productN l≤2^l.length*numerator L*productA l := by
  induction l generalizing L with
  | nil =>
    have e : L=[] := List.forall₂_nil_right_iff.mp h
    simp [e,numerator,productN,productA]
  | cons v l ih =>
    by_cases one : v.e=1
    · rw [show repeated (v::l)=repeated l by simp [repeated,one]] at h
      have tail := ih L h
      have head : v.value≤2*v.count := by rw [count_single v one]; simp [PrimePower.value,one]
      simp only [List.length_cons,pow_succ]
      change _*(v.value*productN l)≤_*_*(v.count*productA l)
      simpa only [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul head tail
    · rw [show repeated (v::l)=v::repeated l by simp [repeated,one]] at h
      obtain ⟨t,rest,low,rel,rfl⟩ := List.forall₂_cons_right_iff.mp h
      have tail := ih rest rel
      have head := (v.ratio_bounds low).1
      simp only [List.length_cons,pow_succ]
      change (t*rest.prod)*(v.value*productN l)≤_*((t+1)*numerator rest)*(v.count*productA l)
      simpa only [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul head tail

theorem feasible_of_solution (l : List PrimePower) (four : l.length=4) {k : ℕ}
    (big : 512≤productA l) (E : (productN l)^2=k*productA l*(productA l-1)+1)
    (L : List ℕ) (h : List.Forall₂ (fun t (v : PrimePower) => t≤v.p) L (repeated l)) :
    feasible k L := by
  let n := productN l
  let b := productA l
  have rat := lower_ratio l L h
  rw [four] at rat
  change L.prod*n≤16*numerator L*b at rat
  change n^2=k*b*(b-1)+1 at E
  change 512≤b at big
  have pred : b-1+1=b := Nat.sub_add_cancel (by omega)
  have gap : 511*k*b^2<512*n^2 := by
    nlinarith only [E,Nat.mul_le_mul_left (k*b) big,congrArg (fun t : ℕ => k*b*t) pred]
  by_cases zp : L.prod=0
  · have np : 0<numerator L := List.prod_pos (by simp +contextual)
    simp [feasible,zp,np]
  apply Nat.lt_of_mul_lt_mul_right (a:=b^2)
  calc
    _ = (511*k*b^2)*L.prod^2 := by ring
    _ < 512*n^2*L.prod^2 := Nat.mul_lt_mul_of_pos_right gap (pow_pos (Nat.pos_of_ne_zero zp) 2)
    _ = 512*(L.prod*n)^2 := by ring
    _ ≤ 512*(16*numerator L*b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rat 2)
    _ = _ := by ring

theorem prime_dvd_product {v : PrimePower} (l : List PrimePower) (mem : v∈l) : v.p∣productN l := by
  induction l with
  | nil => simp at mem
  | cons w l ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ v.ep.ne') _
    · exact dvd_mul_of_dvd_right (ih h) _

theorem floor_valid (l : List PrimePower) (ord : l.Pairwise (fun v w => v.p<w.p)) {k : ℕ}
    (hk : 4≤k) (E : (productN l)^2=k*productA l*(productA l-1)+1) :
    List.Forall₂ (fun t (v : PrimePower) => t≤v.p) (floorList k (repeated l).length 3) (repeated l) := by
  apply floor_le
  · intro v hv
    have mem := (List.mem_filter.mp hv).1
    exact prime_allowed v.prime v.lower (prime_dvd_product l mem) hk (positive_count l) E
  · exact ord.filter _
  · exact fun v _ => v.lower
end OrdowskiHigh

/-! Turn upper bounds on a prefix of the repeated prime bases into a height bound. -/
namespace OrdowskiHigh
open OrdowskiThree OrdowskiMixed OrdowskiFamily

def raised (L : List ℕ) (j B : ℕ) := L.take j ++ (L.drop j).map (max B)

theorem raise_valid {L : List ℕ} {rs : List PrimePower}
    (rel : List.Forall₂ (fun t (v : PrimePower) => t≤v.p) L rs)
    (ord : rs.Pairwise (fun v w => v.p<w.p)) (j B : ℕ) (hj : j<rs.length) (low : B≤rs[j].p) :
    List.Forall₂ (fun t (v : PrimePower) => t≤v.p) (raised L j B) rs := by
  induction rel generalizing j with
  | nil => simp at hj
  | @cons t v fs vs h tail ih =>
    have sorted := List.pairwise_cons.mp ord
    cases j with
    | zero =>
      have ub : ∀ w∈v::vs,B≤w.p := by
        intro w mem
        rcases List.mem_cons.mp mem with rfl|hw
        · exact low
        · exact low.trans (sorted.1 w hw).le
      change List.Forall₂ _ (((t::fs).map (max B))) (v::vs)
      apply List.forall₂_map_left_iff.mpr
      have go {f : List ℕ} {s : List PrimePower}
          (linked : List.Forall₂ (fun t (v : PrimePower) => t≤v.p) f s)
          (all : ∀ w∈s,B≤w.p) : List.Forall₂ (fun t (w : PrimePower) => max B t≤w.p) f s := by
        induction linked with
        | nil => exact .nil
        | cons a b i =>
          apply List.Forall₂.cons
          · exact max_le (all _ (by simp)) a
          · exact i (fun w hw => all w (List.mem_cons_of_mem _ hw))
      exact go (.cons h tail) ub
    | succ j =>
      change List.Forall₂ _ (t::raised fs j B) (v::vs)
      exact .cons h (ih sorted.2 j (by simpa using hj) low)

def capsCheck (k : ℕ) (L : List ℕ) : ℕ → List ℕ → Bool
  | _,[] => true
  | j,s::ss => decide (¬feasible k (raised L j (2^s))) && capsCheck k L (j+1) ss

theorem prefix_product (l : List PrimePower) (four : l.length=4)
    (ord : l.Pairwise (fun v w => v.p<w.p)) {k : ℕ} (hk : 4≤k)
    (big : 512≤productA l) (E : (productN l)^2=k*productA l*(productA l-1)+1)
    (ss : List ℕ) (len : ss.length≤(repeated l).length)
    (check : capsCheck k (floorList k (repeated l).length 3) 0 ss=true) :
    (((repeated l).take ss.length).map PrimePower.p).prod≤2^ss.sum := by
  let rs := repeated l
  let L := floorList k rs.length 3
  have base := floor_valid l ord hk E
  have sorted : rs.Pairwise (fun v w => v.p<w.p) := ord.filter _
  have rank (i s : ℕ) (hi : i<rs.length) (bad : ¬feasible k (raised L i (2^s))) : rs[i].p≤2^s := by
    by_contra! gt
    exact bad (feasible_of_solution l four big E _ (raise_valid base sorted i _ hi gt.le))
  have go (vs : List PrimePower) (j : ℕ) (ex : List ℕ)
      (fit : ex.length≤vs.length) (good : capsCheck k L j ex=true)
      (rule : ∀ i s (hi : i<vs.length), ¬feasible k (raised L (j+i) (2^s)) → vs[i].p≤2^s) :
      ((vs.take ex.length).map PrimePower.p).prod≤2^ex.sum := by
    induction ex generalizing vs j with
    | nil => simp
    | cons s ex ih =>
      cases vs with
      | nil => simp at fit
      | cons v vs =>
        obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp good
        have h := rule 0 s (by simp) (by simpa using of_decide_eq_true first)
        have tail := ih vs (j+1) (by simpa using fit) rest (by
          intro i t hi bad
          apply rule (i+1) t (by simpa using hi)
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bad)
        simpa [pow_add] using Nat.mul_le_mul h tail
  exact go rs 0 ss len check (by simpa using rank)

theorem scales_perm (l : List PrimePower) :
    (((repeated l).map PrimePower.p)++l.map PrimePower.value).Perm (scales (l.map encode)) := by
  induction l with
  | nil => exact .nil
  | cons v l ih =>
    by_cases one : v.e=1
    · have e : repeated (v::l)=repeated l := by simp [repeated,one]
      rw [e]
      have hp : v.value=v.p := by simp [PrimePower.value,one]
      simpa [scales,encode,Atom.scales,one,hp] using
        (List.perm_middle (a:=v.value) (l₁:=(repeated l).map PrimePower.p) (l₂:=l.map PrimePower.value)).trans
          (ih.cons v.value)
    · have e : repeated (v::l)=v::repeated l := by simp [repeated,one]
      rw [e]
      simpa [scales,encode,Atom.scales,one,component,PrimePower.value] using
        (((List.perm_middle (a:=v.value) (l₁:=(repeated l).map PrimePower.p) (l₂:=l.map PrimePower.value)).trans
          (ih.cons v.value)).cons v.p)

theorem prefix_size (l : List PrimePower) (four : l.length=4) {k : ℕ}
    (ord : l.Pairwise (fun v w => v.p<w.p)) (lo : 256≤k) (hi : k<1024) (ns : ¬IsSquare k)
    (big : 512≤productA l) (E : (productN l)^2=k*productA l*(productA l-1)+1)
    (ss : List ℕ) (len : ss.length≤(repeated l).length)
    (check : capsCheck k (floorList k (repeated l).length 3) 0 ss=true) :
    productN l≤2^((fun t : ℕ => 30+t*3)^[4+(repeated l).length-ss.length] ss.sum) := by
  let ps := (repeated l).map PrimePower.p
  let pre := ps.take ss.length
  let rest := ps.drop ss.length++l.map PrimePower.value
  have perm : (pre++rest).Perm (scales (l.map encode)) := by
    simpa only [pre,rest,←List.append_assoc,List.take_append_drop] using scales_perm l
  have bound : pre.prod≤2^ss.sum := by
    simpa [pre,ps,List.map_take] using prefix_product l four ord (by omega) big E ss len check
  have size : rest.length=4+(repeated l).length-ss.length := by
    simp only [rest,List.length_append,List.length_drop,ps,List.length_map,four]; omega
  obtain ⟨vals,rat⟩ := encoded_list l
  have d : (l.map encode).length=4 := by simpa using four
  have coef : (1+2*(l.map encode).length)*k*(2^(l.map encode).length)^4≤2^30 := by rw [d]; omega
  have ans := family_prefix (l.map encode) pre rest perm bound (by omega : 1≤k) (by omega : 1≤productA l)
    ns (by simpa [vals] using E) (by simpa [vals] using rat) coef
  rwa [vals,size] at ans
end OrdowskiHigh

namespace OrdowskiHigh

def heightRows : List (List ℕ) := [[0,61221,56847,54660,54660,52473,52473,52473,52473,50286,50286,50286,50286,50286,50286,50286],[50286,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099],[48099,0,48099,45912,45912,21855,21126,45912,45912,45912,45912,21126,22584,45912,45912,45912],[45912,21126,24042,45912,9948,45912,45912,45912,45912,21126,21126,20397,45912,45912,45912,45912],[8247,0,43725,43725,0,45912,19668,43725,45912,43725,43725,18939,43725,8004,8004,19668],[18939,43725,0,21126,18939,8004,43725,2982,20397,0,43725,43725,0,0,8247,20397],[43725,19668,43725,41538,0,43725,19668,0,19668,0,43725,0,43725,19668,3063,43725],[3225,0,3387,0,21855,43725,8004,0,0,20397,0,20397,7275,8490,43725,7518],[2901,0,3144,19668,18210,0,0,43725,18939,8247,0,18210,7761,18210,0,0],[0,2982,19668,0,19668,2901,2739,18210,0,41538,0,0,18210,0,2901,0],[7518,18210,41538,0,0,3063,18210,7518,0,0,0,41538,7032,7518,7275,0],[8247,0,0,7275,39351,18210,0,0,0,0,18210,0,2901,41538,0,0],[0,3144,0,0,3144,0,41538,0,7032,7518,0,0,0,0,0,20397],[0,0,0,7518,0,0,2577,0,19668,0,0,0,0,16023,0,17481],[0,17481,7032,0,0,0,0,2901,0,0,18210,0,0,0,0,0],[0,2739,0,18210,2658,0,0,0,2820,2496,0,7032,17481,0,0,0],[7518,0,0,0,0,17481,0,0,0,0,2739,0,0,0,18210,2577],[0,0,0,0,0,0,0,17481,0,2577,0,0,0,0,2739,0],[8490,0,0,6546,0,0,0,0,0,0,2739,0,0,0,0,0],[0,0,16752,0,0,0,0,0,0,0,0,7275,0,0,0,0],[0,2820,0,0,0,0,2820,0,0,0,0,0,0,16752,0,0],[2739,0,0,0,0,0,8004,0,0,0,0,0,0,0,0,16752],[0,0,0,0,0,0,0,0,0,2415,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,2739,0,0,0,0,0,0,0,0,16752,0,0,0],[0,0,0,0,0,6546,0,0,0,0,0,0,0,0,2496,0],[0,0,0,0,0,0,0,7032,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,6546,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,2658,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,6789,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,6546,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,2415,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,2334,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

def choiceRows : List (List ℕ) := [[0,1,2,3,4,5,5,6,6,7,7,7,7,8,8,8],[8,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10],[10,0,11,12,12,13,14,12,12,12,12,14,15,12,12,12],[12,16,17,12,18,19,19,19,19,20,20,21,19,19,19,19],[22,0,23,24,0,25,26,27,28,27,27,29,27,30,31,26],[29,27,0,32,29,31,27,33,34,0,27,27,0,0,35,36],[37,38,27,39,0,27,40,0,41,0,27,0,42,26,43,27],[44,0,45,0,46,37,47,0,0,48,0,49,50,51,37,52],[53,0,54,55,56,0,0,42,57,58,0,56,59,60,0,0],[0,61,40,0,41,53,62,63,0,64,0,0,65,0,66,0],[67,68,69,0,0,70,56,71,0,0,0,69,72,73,74,0],[75,0,0,50,76,56,0,0,0,0,56,0,53,69,0,0],[0,77,0,0,78,0,79,0,80,81,0,0,0,0,0,82],[0,0,0,81,0,0,83,0,55,0,0,0,0,84,0,85],[0,86,87,0,0,0,0,88,0,0,89,0,0,0,0,0],[0,90,0,91,92,0,0,0,93,94,0,95,96,0,0,0],[97,0,0,0,0,98,0,0,0,0,99,0,0,0,100,83],[0,0,0,0,0,0,0,101,0,83,0,0,0,0,102,0],[103,0,0,104,0,0,0,0,0,0,99,0,0,0,0,0],[0,0,105,0,0,0,0,0,0,0,0,106,0,0,0,0],[0,107,0,0,0,0,108,0,0,0,0,0,0,109,0,0],[99,0,0,0,0,0,110,0,0,0,0,0,0,0,0,109],[0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,112,0,0,0,0,0,0,0,0,109,0,0,0],[0,0,0,0,0,113,0,0,0,0,0,0,0,0,114,0],[0,0,0,0,0,0,0,115,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,116,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,117,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,118,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,119,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,120,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,121,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

def selectRow (rows : List (List ℕ)) (k : ℕ) : ℕ :=
  let row := (rows[(k-256)/16]?).getD []
  (row[k%16]?).getD 0

def height (k : ℕ) : ℕ := selectRow heightRows k

def capRows : List (List ℕ) := [[0,0,0,0,0],[0,1,2,2,3],[0,4,5,1,1],[0,6,4,5,5],[0,6,4,4,5],[0,7,6,4,4],[0,7,6,6,4],[0,8,7,6,6],[0,8,7,7,6],[0,9,8,7,7],[0,9,8,8,7],[0,10,8,8,7],[0,10,9,8,8],[0,0,11,12,13],[0,0,14,15,12],[0,0,16,13,17],[0,0,11,12,12],[0,0,18,19,20],[0,0,0,21,22],[0,10,9,9,8],[0,0,11,16,12],[0,0,14,11,15],[0,0,0,23,24],[0,10,10,9,9],[0,10,9,9,9],[0,25,9,9,8],[0,0,26,14,11],[0,25,10,9,9],[0,25,10,9,8],[0,0,26,14,14],[0,0,0,27,23],[0,0,0,28,23],[0,0,29,30,30],[0,0,0,0,31],[0,0,32,16,16],[0,0,0,33,24],[0,0,34,11,16],[0,25,10,10,9],[0,0,34,11,11],[0,25,25,10,10],[0,0,26,34,11],[0,0,35,34,11],[0,25,25,10,9],[0,0,0,0,36],[0,0,0,0,37],[0,0,0,0,38],[0,0,39,40,18],[0,0,0,41,42],[0,0,43,44,39],[0,0,32,29,16],[0,0,0,45,46],[0,0,0,47,48],[0,0,0,45,28],[0,0,0,0,49],[0,0,0,0,50],[0,0,51,32,29],[0,0,52,26,34],[0,0,51,32,32],[0,0,0,47,53],[0,0,0,33,47],[0,0,35,51,43],[0,0,0,0,54],[0,0,0,0,55],[0,0,26,34,34],[0,56,10,10,10],[0,0,35,34,34],[0,0,0,0,57],[0,0,0,46,33],[0,0,52,34,34],[0,56,25,10,10],[0,0,0,0,58],[0,0,0,59,33],[0,0,0,60,59],[0,0,0,61,62],[0,0,0,60,46],[0,0,0,63,53],[0,56,25,25,25],[0,0,0,0,64],[0,0,0,0,65],[0,56,25,25,10],[0,0,0,66,67],[0,0,0,61,33],[0,0,44,68,39],[0,0,0,0,69],[0,0,70,52,52],[0,0,70,71,26],[0,0,72,73,73],[0,0,0,60,61],[0,0,0,0,74],[0,0,75,51,43],[0,0,0,0,76],[0,0,75,72,43],[0,0,0,0,77],[0,0,0,0,78],[0,0,0,0,79],[0,0,0,80,81],[0,0,75,51,51],[0,0,0,80,33],[0,0,52,35,51],[0,0,0,0,82],[0,0,83,35,34],[0,0,83,35,51],[0,0,0,0,84],[0,0,0,85,86],[0,0,0,87,60],[0,0,52,35,35],[0,0,0,88,41],[0,0,0,0,89],[0,0,0,0,90],[0,0,91,52,35],[0,0,0,92,85],[0,0,0,0,93],[0,0,0,0,94],[0,0,0,95,96],[0,0,0,0,97],[0,0,0,98,81],[0,0,0,98,99],[0,0,0,0,100],[0,0,0,101,80],[0,0,0,101,60],[0,0,0,0,102],[0,0,0,0,103]]

def capValues : List (List ℕ) := [[],[11],[12],[13],[9],[10],[8],[7],[6],[5],[4],[5,7],[6,8],[6,9],[5,6],[6,7],[5,8],[6,10],[5,10],[5,11],[6,12],[5,6,12],[6,7,13],[5,6,7],[5,6,8],[3],[4,5],[5,5,5],[5,5,6],[4,8],[5,9],[5,5,6,6],[4,7],[4,5,7],[4,6],[3,5],[5,5,6,7],[5,5,6,9],[5,5,6,11],[4,9],[4,10],[3,5,7],[4,6,8],[3,7],[3,8],[4,4,5],[4,5,6],[4,5,8],[5,6,9],[4,5,5,7],[4,6,6,8],[3,6],[3,4],[4,6,9],[4,5,5,8],[4,4,5,6],[2],[3,4,6,8],[4,5,6,8],[4,4,6],[3,4,5],[3,5,6],[3,6,7],[3,5,8],[4,5,6,9],[3,5,6,10],[3,4,4],[4,5,5],[3,9],[3,4,5,5],[3,3],[4,4],[2,6],[2,7],[3,5,5,8],[2,5],[3,5,5,6],[4,4,5,5],[3,5,5,7],[3,4,4,5],[3,4,6],[3,4,7],[3,4,5,7],[2,4],[3,4,6,6],[3,5,10],[3,6,11],[3,3,4],[2,5,6],[3,4,4,9],[3,4,5,8],[2,3],[2,4,9],[3,3,4,5],[2,5,5,7],[2,4,5],[2,4,6],[2,4,5,5],[2,3,6],[2,3,7],[2,4,5,7],[2,3,4],[2,3,4,6],[2,3,4,5]]

def proposal (k r : ℕ) : List ℕ :=
  let row := (capRows[selectRow choiceRows k]?).getD []
  (capValues[(row[r]?).getD 0]?).getD []

end OrdowskiHigh

end OrdowskiExternalHigh
