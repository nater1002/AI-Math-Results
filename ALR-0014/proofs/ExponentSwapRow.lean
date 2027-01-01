import ExponentSwapGain
import Ordowski224PrimePower
import Mathlib.Data.Nat.GCD.BigOperators

/-! # The analytic gain belongs to the actual local squared residue count -/
open scoped BigOperators Classical
namespace Ordowski.Rearrange
open Ordowski224
noncomputable section

private theorem mono_of_local {D : Set ℝ} {f : ℝ→ℝ} (hD : Convex ℝ D)
    (hf : ∀ x∈D, ∃ y,HasDerivAt f y x ∧ 0≤y) : MonotoneOn f D :=
  monotoneOn_of_deriv_nonneg hD
    (fun x hx => (hf x hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x (interior_subset hx)).choose_spec.1.deriv ▸ (hf x (interior_subset hx)).choose_spec.2)

theorem log_gain_between {a b x y : ℝ} (t : ℕ) (ha : 1≤a) (ha' : a≤2) (hb : 1≤b) (hb' : b≤2)
    (hx : 0<x) (hxy : x≤y) (hy : y≤1/3) :
    (y^(t+1)-x^(t+1))/16 ≤ Real.log (gain a b t y)-Real.log (gain a b t x) ∧
    Real.log (gain a b t y)-Real.log (gain a b t x) ≤ 2*(y^(t+1)-x^(t+1)) := by
  let D := Set.Ioc (0:ℝ) (1/3)
  have hX : x∈D := ⟨hx,hxy.trans hy⟩
  have hY : y∈D := ⟨hx.trans_le hxy,hy⟩
  have dPow (z : ℝ) : HasDerivAt (fun w : ℝ => w^(t+1)) (((t:ℝ)+1)*z^t) z := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.add_one_sub_one] using hasDerivAt_pow (t+1) z
  have m1 : MonotoneOn (fun z => Real.log (gain a b t z)-z^(t+1)/16) D := by
    apply mono_of_local (convex_Ioc _ _)
    intro z hz
    obtain ⟨v,h,lo,_⟩ := log_gain_deriv t ha ha' hb hb' hz.1 hz.2
    exact ⟨_,h.sub ((dPow z).div_const 16),by linarith only [lo]⟩
  have m2 : MonotoneOn (fun z => 2*z^(t+1)-Real.log (gain a b t z)) D := by
    apply mono_of_local (convex_Ioc _ _)
    intro z hz
    obtain ⟨v,h,_,ub⟩ := log_gain_deriv t ha ha' hb hb' hz.1 hz.2
    exact ⟨_,((dPow z).const_mul 2).sub h,by linarith only [ub]⟩
  have lo:=m1 hX hY hxy
  have hi:=m2 hX hY hxy
  dsimp at lo hi
  constructor <;> linarith

def ca (e : ℕ) : ℝ := if Even e then 1 else 2
def cb (e : ℕ) : ℝ := if Even e then 2 else 1
def err (e : ℕ) (z : ℝ) : ℝ := ca e*z^e+cb e*z^(e+1)
def row (p e : ℕ) : ℝ := (p:ℝ)^e/(residueCount (p^e):ℝ)

theorem coeffs (e : ℕ) : 1≤ca e ∧ ca e≤2 ∧ 1≤cb e ∧ cb e≤2 := by
  unfold ca cb; split <;> norm_num

theorem coeff_flip (e : ℕ) : ca (e+1)=cb e ∧ cb (e+1)=ca e := by
  by_cases h : Even e <;> simp [ca,cb,Nat.even_add,h]

private theorem count_eq {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    2*((p:ℝ)+1)*(residueCount (p^e):ℝ)=(p:ℝ)^(e+1)+ca e*p+cb e := by
  have h := residueCount_odd_prime_power hp ho e
  by_cases he : Even e
  · simp [he] at h
    have h' : 2*((p:ℝ)+1)*(residueCount (p^e):ℝ)=(p:ℝ)^(e+1)+((p:ℝ)+2) := by exact_mod_cast h
    rw [h']; simp [ca,cb,he]; ring
  · simp [he] at h
    have h' : 2*((p:ℝ)+1)*(residueCount (p^e):ℝ)=(p:ℝ)^(e+1)+(2*(p:ℝ)+1) := by exact_mod_cast h
    rw [h']; simp [ca,cb,he]; ring

theorem row_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0<row p e := by
  unfold row
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have cp : 0<(residueCount (p^e):ℝ) := by exact_mod_cast residueCount_pos _
  positivity

theorem row_payment {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    row p e*(1+err e (1/(p:ℝ)))=2*(1+1/(p:ℝ)) := by
  have pp : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  have cp : (residueCount (p^e):ℝ)≠0 := by exact_mod_cast (residueCount_pos _).ne'
  have heq : (p:ℝ)^(e+1) * (1+err e (1/(p:ℝ))) = 2*((p:ℝ)+1)*(residueCount (p^e):ℝ) := by
    rw [count_eq hp ho e]; unfold err
    rw [pow_succ]
    simp only [one_div,inv_pow]
    field_simp
    ring
  have heq' : 1+err e (1/(p:ℝ)) = 2*((p:ℝ)+1)*(residueCount (p^e):ℝ)/(p:ℝ)^(e+1) := by
    apply (eq_div_iff (pow_ne_zero (e+1) pp)).mpr
    rw [mul_comm]; exact heq
  rw [heq']
  unfold row
  rw [pow_succ]
  field_simp

theorem row_true_gain {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    row p (t+2) / row p (t+1)=gain (ca (t+1)) (cb (t+1)) t (1/(p:ℝ)) := by
  let x := 1/(p:ℝ)
  let a := ca (t+1)
  let b := cb (t+1)
  have hp3 : 3≤p := by obtain ⟨k,hk⟩:=ho; have := hp.two_le; omega
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hx : 0<x := by dsimp [x]; positivity
  have hx3 : x≤1/3 := by dsimp [x]; apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hp3
  obtain ⟨ca1,ca2,cb1,cb2⟩ := coeffs (t+1)
  have dPos : 0<den a b t x := by linarith only [(gain_bounds t ca1 ca2 cb1 cb2 hx hx3).1]
  have hflip:=coeff_flip (t+1)
  have ds : den a b t x=1+err (t+2) x := by
    unfold den err
    rw [hflip.1,hflip.2]
    dsimp [a,b]; ring
  have ns : num a t x=err (t+1) x - err (t+2) x := by
    unfold num err
    rw [hflip.1,hflip.2]
    dsimp [a,b]; simp only [pow_succ]; ring
  have hrel : row p (t+2)*den a b t x=row p (t+1)*(den a b t x+num a t x) := by
    rw [ds,ns]
    have h1:=row_payment hp ho (t+1)
    have h2:=row_payment hp ho (t+2)
    change row p (t+1)*(1+err (t+1) x)=_ at h1
    change row p (t+2)*(1+err (t+2) x)=_ at h2
    rw [show 1+err (t+2) x+(err (t+1) x-err (t+2) x)=1+err (t+1) x by ring,h1,h2]
  change row p (t+2)/row p (t+1)=1+num a t x/den a b t x
  field_simp [(row_pos hp (t+1)).ne',dPos.ne']
  linarith only [hrel]

theorem actual_row_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q)
    (hpq : p<q) (t : ℕ) :
    let D := (1/(p:ℝ))^(t+1)-(1/(q:ℝ))^(t+1)
    let delta := (Real.log (row p (t+2))-Real.log (row p (t+1))) -
                 (Real.log (row q (t+2))-Real.log (row q (t+1)))
    D/16 ≤ delta ∧ delta ≤ 2*D := by
  dsimp
  rw [← Real.log_div (row_pos hp _).ne' (row_pos hp _).ne',
      ← Real.log_div (row_pos hq _).ne' (row_pos hq _).ne',row_true_gain hp hop,row_true_gain hq hoq]
  obtain ⟨ha,ha',hb,hb'⟩:=coeffs (t+1)
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have qq : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hp3 : 3≤p := by obtain ⟨k,hk⟩:=hop; have := hp.two_le; omega
  apply log_gain_between t ha ha' hb hb' (by positivity)
    (one_div_le_one_div_of_le pp (by exact_mod_cast hpq.le))
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3))

#print axioms actual_row_step
end
end Ordowski.Rearrange
