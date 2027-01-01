import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Local derivative price of interchanging increasing genuine prime exponents

Here t+1 is the starting exponent, and a,b are the parity coefficients 1,2
or 2,1.  The analytic bound is valid on 0<z≤1/3, with both constants
uniform in all exponents. No unproved external estimate is used.
-/
namespace Ordowski.Rearrange
noncomputable section

def den (a b : ℝ) (t : ℕ) (z : ℝ) := 1+b*z^(t+2)+a*z^(t+3)
def num (a : ℝ) (t : ℕ) (z : ℝ) := a*z^(t+1)*(1-z^2)
def gain (a b : ℝ) (t : ℕ) (z : ℝ) := 1+num a t z / den a b t z
def jac (a b : ℝ) (t : ℕ) (z : ℝ) :=
    ((t:ℝ)+1)-((t:ℝ)+3)*z^2-b*z^(t+2)*(1+z^2)-2*a*z^(t+3)

private theorem powDer (n : ℕ) (z : ℝ) :
    HasDerivAt (fun y : ℝ => y^(n+1)) (((n:ℝ)+1)*z^n) z := by
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_one_sub_one] using hasDerivAt_pow (n+1) z

theorem gain_deriv (a b : ℝ) (t : ℕ) (z : ℝ) (hd : den a b t z≠0) :
    HasDerivAt (gain a b t) (a*z^t*jac a b t z / (den a b t z)^2) z := by
  have hn := (((hasDerivAt_const z a).mul (powDer t z)).mul
    ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_pow 2 z)))
  have hden := (((hasDerivAt_const z (1:ℝ)).add ((hasDerivAt_const z b).mul (powDer (t+1) z))).add
    ((hasDerivAt_const z a).mul (powDer (t+2) z)))
  have h := (hasDerivAt_const z (1:ℝ)).add (hn.div hden hd)
  convert h using 1
  · rfl
  · unfold jac den
    simp [pow_succ]; ring

theorem gain_bounds {a b z : ℝ} (t : ℕ) (ha : 1≤a) (ha' : a≤2) (hb : 1≤b) (hb' : b≤2)
    (hz : 0<z) (hz3 : z≤1/3) :
    1≤den a b t z ∧ (den a b t z)^2≤2 ∧ 1≤gain a b t z ∧ gain a b t z≤2 ∧
    (22/81)*((t:ℝ)+1)≤jac a b t z ∧ jac a b t z≤((t:ℝ)+1) := by
  have hza := hz.le
  have haz : 0≤a := by linarith
  have hbz : 0≤b := by linarith
  have hx : z≤1 := by linarith
  have hzp : z^2≤1/9 := by
    have hh := mul_le_mul hz3 hz3 hz.le (show (0:ℝ)≤1/3 by norm_num)
    nlinarith only [hh]
  have pbound (k : ℕ) : z^(t+k) ≤ (1/3:ℝ)^k := by
    rw [pow_add]
    simpa only [one_mul] using mul_le_mul (pow_le_one₀ hz.le hx) (pow_le_pow_left₀ hz.le hz3 k)
      (pow_nonneg hz.le k) zero_le_one
  have pp1 := pbound 1
  have pp2 := pbound 2
  have pp3 := pbound 3
  norm_num only [one_div,pow_one,inv_pow,one_pow] at pp1 pp2 pp3
  have b2 : b*z^(t+2) ≤ 2/9 := by
    calc _ ≤ 2*((1/3:ℝ)^2) := mul_le_mul hb' (pbound 2) (pow_nonneg hza _) (by norm_num)
         _ = _ := by norm_num
  have a3 : a*z^(t+3) ≤ 2/27 := by
    calc _ ≤ 2*((1/3:ℝ)^3) := mul_le_mul ha' (pbound 3) (pow_nonneg hza _) (by norm_num)
         _ = _ := by norm_num
  have tb : b*z^(t+2)*(1+z^2) ≤ 20/81 := by
    calc _ ≤ (2/9)*(1+1/9) := mul_le_mul b2 (by linarith) (by positivity) (by norm_num)
         _ = _ := by norm_num
  have h1 : 1≤den a b t z := by
    unfold den; nlinarith only [mul_nonneg hbz (pow_nonneg hza (t+2)),mul_nonneg haz (pow_nonneg hza (t+3))]
  have dh : den a b t z ≤ 4/3 := by unfold den; linarith
  have dpos : 0<den a b t z := by linarith
  have gpos : 0≤num a t z := by unfold num; exact mul_nonneg (by positivity) (by linarith)
  have gp : 1≤gain a b t z := by unfold gain; linarith only [div_nonneg gpos dpos.le]
  have gh : gain a b t z ≤ 2 := by
    unfold gain
    have nb : num a t z ≤ 1 := by
      unfold num
      have p1 : a*z^(t+1) ≤ 2*(1/3:ℝ)^1 := mul_le_mul ha' (pbound 1) (by positivity) (by norm_num)
      nlinarith [mul_nonneg (show 0≤a*z^(t+1) by positivity) (sq_nonneg z)]
    have hh : num a t z / den a b t z ≤ 1 := (div_le_one dpos).mpr (nb.trans h1)
    linarith
  refine ⟨h1,?_,gp,gh,?_,?_⟩
  · nlinarith only [mul_le_mul dh dh dpos.le (show (0:ℝ)≤4/3 by norm_num)]
  · unfold jac
    have htz : 0≤(t:ℝ) := by positivity
    have part := mul_le_mul_of_nonneg_left hzp (show 0≤(t:ℝ)+3 by positivity)
    linarith only [part,tb,a3,htz]
  · unfold jac
    have z0 : 0≤((t:ℝ)+3)*z^2 := by positivity
    have z1 : 0≤b*z^(t+2)*(1+z^2) := by positivity
    have z2 : 0≤2*a*z^(t+3) := by positivity
    linarith

theorem log_gain_deriv {a b z : ℝ} (t : ℕ) (ha : 1≤a) (ha' : a≤2) (hb : 1≤b)
    (hb' : b≤2) (hz : 0<z) (hz3 : z≤1/3) :
    ∃ y, HasDerivAt (fun x => Real.log (gain a b t x)) y z ∧
      (((t:ℝ)+1)/16)*z^t ≤ y ∧ y ≤ 2*((t:ℝ)+1)*z^t := by
  obtain ⟨hD,hD2,hG,hG2,hJ,hJ2⟩ := gain_bounds t ha ha' hb hb' hz hz3
  let L := (den a b t z)^2 * gain a b t z
  have dp : 0<den a b t z := by linarith
  have gp : 0<gain a b t z := by linarith
  have lmin : 1≤L := by
    have dh : 1≤(den a b t z)^2 := by nlinarith
    simpa [L] using mul_le_mul dh hG zero_le_one (sq_nonneg (den a b t z))
  have lmax : L≤4 := by dsimp [L]; nlinarith only [mul_le_mul hD2 hG2 gp.le (show (0:ℝ)≤2 by norm_num)]
  have lp : 0<L := by linarith
  have eq : a*z^t*jac a b t z/(den a b t z)^2/gain a b t z =
      (a*jac a b t z/L)*z^t := by dsimp [L]; field_simp
  refine ⟨(a*jac a b t z/L)*z^t,eq ▸ (gain_deriv a b t z dp.ne').log gp.ne',?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz.le _)
    apply (le_div_iff₀ lp).mpr
    have htz : (0:ℝ) ≤ t := by positivity
    have jz : 0≤jac a b t z := by linarith
    have hl := mul_le_mul_of_nonneg_left lmax (show 0≤((t:ℝ)+1)/16 by positivity)
    have hj := mul_le_mul_of_nonneg_right ha jz
    linarith only [hl,hj,hJ,htz]
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz.le _)
    apply (div_le_iff₀ lp).mpr
    have jz : 0≤jac a b t z := by
      have htz : 0≤(t:ℝ) := by positivity
      linarith only [hJ,htz]
    nlinarith only [mul_le_mul_of_nonneg_right ha' jz,hJ2,
      mul_le_mul_of_nonneg_left lmin (show (0:ℝ)≤2*((t:ℝ)+1) by positivity)]

#print axioms log_gain_deriv
end
end Ordowski.Rearrange
