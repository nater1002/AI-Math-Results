import Ordowski224ScaleAlgebra

set_option autoImplicit false

namespace Ordowski224.Scales

def Atom.scale (e : Atom) : ℚ := (e.x:ℚ) / e.d
def Atom.cost (e : Atom) : ℚ := (e.g:ℚ) / e.d
def weight (L : ℚ) (a : Point) := 100 * L * a.v
def error (S K : ℕ) (a : Point) : ℚ := (|norm S K a|:ℤ) / (a.v:ℚ)^2

theorem Atom.dpos (e : Atom) : (0:ℚ) < e.d := by exact_mod_cast e.hd
theorem Atom.sone (e : Atom) : 1 ≤ e.scale :=
  (one_le_div e.dpos).mpr (by exact_mod_cast e.hdx)
theorem Atom.cone (e : Atom) : 1 ≤ e.cost :=
  (one_le_div e.dpos).mpr (by exact_mod_cast e.hdg)
theorem Atom.gbound (e : Atom) : (e.g:ℚ) ≤ 5 * e.cost^2 := by
  have hg : (0:ℚ) < e.g := by exact_mod_cast e.gpos
  have hd : (e.d:ℚ)^2 ≤ 5 * e.g := by exact_mod_cast e.hsq
  rw [Atom.cost,div_pow,←mul_div_assoc, le_div_iff₀ (pow_pos e.dpos _)]
  nlinarith [mul_le_mul_of_nonneg_left hd hg.le]

theorem Atom.dbound (e : Atom) : (e.d:ℚ) ≤ 5 * e.cost^2 :=
  (by exact_mod_cast e.hdg : (e.d:ℚ) ≤ e.g).trans e.gbound

theorem weight_one {L : ℚ} (hL : 1 ≤ L) (a : Point) : 1 ≤ weight L a := by
  unfold weight
  have hv : (1:ℚ) ≤ a.v := by exact_mod_cast a.hv
  nlinarith

structure Step (S K : ℕ) (L : ℚ) (a b : Point) where
  e : Atom
  move : Move a b e
  base : 1 ≤ L
  nz : norm S K a ≠ 0
  bound : 100 * e.scale * (|norm S K a|:ℤ) ≤ (weight L a)^2

variable {S K : ℕ} {L : ℚ} {a b c d : Point}

theorem Step.linear (i : Step S K L a b) :
    weight L b * i.e.g ≤ 2 * weight L a * i.e.x := by
  have hmove : (b.v:ℚ)*i.e.g = a.v*(i.e.w:ℚ) := by exact_mod_cast i.move.2
  have hw : (i.e.w:ℚ) ≤ 2*i.e.x := by
    exact_mod_cast (by have := i.e.whi; have := i.e.hdx; omega : i.e.w ≤ 2*i.e.x)
  have hL := i.base
  unfold weight
  rw [mul_assoc, hmove]
  have hv : (0:ℚ) < a.v := by exact_mod_cast a.hv
  nlinarith only [mul_le_mul_of_nonneg_left hw
    (by positivity : (0:ℚ) ≤ 100*L*a.v)]

theorem Step.raw (i : Step S K L a b) :
    weight L b * i.e.cost ≤ 2 * weight L a * i.e.scale := by
  rw [Atom.cost,Atom.scale,←mul_div_assoc,←mul_div_assoc]
  exact div_le_div_of_nonneg_right i.linear i.e.dpos.le

theorem Step.single (i : Step S K L a b) :
    weight L b * i.e.cost ≤ (weight L a)^3 := by
  have h1 := i.e.sone
  have h2 : (1:ℚ) ≤ (|norm S K a|:ℤ) := by exact_mod_cast Int.one_le_abs i.nz
  have hs : 2 * i.e.scale ≤ (weight L a)^2 := by nlinarith [i.bound]
  have hw := weight_one i.base a
  apply le_trans i.raw
  nlinarith only [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ weight L a)]

theorem Step.single_plain (i : Step S K L a b) : weight L b ≤ (weight L a)^3 := by
  apply le_trans _ i.single
  have hw := weight_one i.base b
  nlinarith [i.e.cone]

private theorem short_step (i : Step S K L a b)
    (h : (i.e.x:ℤ) ≤ (i.e.d:ℤ)^2 * |norm S K a|) :
    weight L b ≤ (weight L a)^2 := by
  have he : (i.e.x:ℚ) ≤ (i.e.d:ℚ)^2 * (|norm S K a|:ℤ) := by exact_mod_cast h
  have hs : i.e.scale ≤ i.e.d * ((|norm S K a|:ℤ):ℚ) := by
    rw [Atom.scale,div_le_iff₀ i.e.dpos]
    nlinarith only [he]
  have hw := weight_one i.base a
  have hb := i.e.cone
  have hs1 := i.e.sone
  have hlim : 100*i.e.scale^2 ≤ 5*i.e.cost^2 * weight L a^2 := by
    have hm := mul_le_mul_of_nonneg_left i.bound i.e.dpos.le
    have ht := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 100*i.e.scale)
    nlinarith only [hm,ht,mul_le_mul_of_nonneg_right i.e.dbound
      (sq_nonneg (weight L a))]
  have hb' : 2 * i.e.scale ≤ weight L a * i.e.cost := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hlim, sq_nonneg i.e.scale]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < i.e.cost)
  apply le_trans i.raw
  nlinarith only [mul_le_mul_of_nonneg_left hb' (by linarith : 0 ≤ weight L a)]

private theorem long_step (i : Step S K L a b) (j : Step S K L b c)
    (h : (i.e.x:ℤ) ≤ 4*(i.e.g:ℤ)^2 * |norm S K b|) :
    weight L c * j.e.cost ≤ weight L a * (weight L b * i.e.cost)^2 := by
  have he : (i.e.x:ℚ) ≤ 4*(i.e.g:ℚ)^2 * ((|norm S K b|:ℤ):ℚ) := by exact_mod_cast h
  have hA := weight_one i.base a
  have hB := weight_one i.base b
  have hs := j.e.sone
  have hx : (0:ℚ) < i.e.x := by exact_mod_cast i.e.xpos
  have hg : (0:ℚ) < i.e.g := by exact_mod_cast i.e.gpos
  have ht : 100*(i.e.x:ℚ)*j.e.scale ≤ 4*(i.e.g:ℚ)^2 * weight L b^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 100*j.e.scale),
      mul_le_mul_of_nonneg_left j.bound (by positivity : (0:ℚ) ≤ 4*(i.e.g:ℚ)^2)]
  have hk : 16*(i.e.g:ℚ) ≤ 100*i.e.cost^2 := by nlinarith [i.e.gbound]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 100*i.e.x)
  calc
    _ ≤ 100*(i.e.x:ℚ)*(2*weight L b*j.e.scale) :=
      mul_le_mul_of_nonneg_left j.raw (by positivity)
    _ ≤ 8*(i.e.g:ℚ)^2 * weight L b^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*weight L b)]
    _ ≤ 16*(i.e.g:ℚ) * weight L a * weight L b^2 * i.e.x := by
      nlinarith only [mul_le_mul_of_nonneg_left i.linear
        (by positivity : (0:ℚ) ≤ 8*i.e.g*weight L b^2)]
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_right hk
        (by positivity : (0:ℚ) ≤ weight L a*weight L b^2*i.e.x)]

theorem Step.pair (i : Step S K L a b) (j : Step S K L b c)
    (hr : regular S K a b i.e) :
    weight L c * j.e.cost ≤ max (weight L a^6) (weight L a*(weight L b*i.e.cost)^2) := by
  rcases regular_bound i.move hr with h|h
  · apply le_max_of_le_left
    apply le_trans j.single
    have hB := weight_one j.base b
    rw [show 6 = 2 * 3 by decide, pow_mul]
    exact pow_le_pow_left₀ (by linarith) (short_step i h) 3
  · exact le_max_of_le_right (long_step i j h)

theorem Step.seven (i : Step S K L a b) (j : Step S K L b c)
    (hr : regular S K a b i.e) : weight L c*j.e.cost ≤ weight L a^7 := by
  have hA := weight_one i.base a
  have hB := weight_one i.base b
  have hi := i.e.cone
  apply le_trans (i.pair j hr)
  refine max_le (pow_le_pow_right₀ hA (by decide)) ?_
  calc
    _ ≤ weight L a*((weight L a)^3)^2 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) i.single 2) (by positivity)
    _ = _ := by ring

theorem Step.eighteen (i : Step S K L a b) (j : Step S K L b c)
    (k : Step S K L c d) (hi : regular S K a b i.e) (hj : regular S K b c j.e) :
    weight L d*k.e.cost ≤ weight L a^18 := by
  have hA := weight_one i.base a
  have hB := weight_one i.base b
  have hC := weight_one i.base c
  have hc := j.e.cone
  apply le_trans (j.pair k hj)
  apply max_le
  · rw [show 18 = 3*6 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) i.single_plain 6
  · calc
      _ ≤ (weight L a)^3*((weight L a)^7)^2 := by
        exact mul_le_mul i.single_plain (pow_le_pow_left₀ (by positivity)
          (i.seven j hi) 2) (by positivity) (by positivity)
      _ = (weight L a)^17 := by ring
      _ ≤ _ := pow_le_pow_right₀ hA (by decide)

end Ordowski224.Scales
