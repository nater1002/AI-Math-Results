import Mathlib.Algebra.QuadraticAlgebra.Integral
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The signed integral quadratic certificate at a two-sided allocation

This file checks the finite algebra in the Jan 1 oriented-ambiguity argument.
It does not assert the narrow ideal-class formula or a contradiction. The
quadratic order is modeled by the exact coefficient pair (x,y) for x+yα
under the monic relation α²=(K-2)α-1. The proofs work over ordinary integers.
-/

namespace Ordowski224.OrientedSigned

abbrev Coeff := Int × Int

def squareCoeff (K : Int) (z : Coeff) : Coeff :=
  (z.1 ^ 2 - z.2 ^ 2, 2 * z.1 * z.2 + (K - 2) * z.2 ^ 2)

def smul (t : Int) (z : Coeff) : Coeff := (t*z.1, t*z.2)

def trace (K : Int) (z : Coeff) : Int := 2*z.1+(K-2)*z.2

def norm (K : Int) (z : Coeff) : Int := z.1 ^ 2+(K-2)*z.1*z.2+z.2 ^ 2

/-- ξ=A(1+α)-1 and the proposed integral square root λ=b(1+α)+uc. -/
def xi (A : Int) : Coeff := (A - 1, A)
def lam (b u c : Int) : Coeff := (b + u*c, b)

/-- Every coefficient pair satisfies its monic integral characteristic polynomial.
Equality below is the two coefficients of z² = tr(z) z - Nm(z). -/
theorem charPoly (K : Int) (z : Coeff) :
    squareCoeff K z = (trace K z * z.1 - norm K z, trace K z * z.2) := by
  rcases z with ⟨x,y⟩
  apply Prod.ext <;> simp [squareCoeff, trace, norm] <;> grind

/-- Exactly the full signed allocation; neither the algebraic output identities
nor a second solution are assumed. In an application A is the actual count. -/
structure Split (N A K : Int) where
  a : Int
  b : Int
  c : Int
  d : Int
  u : Int
  v : Int
  ab : a*b = A
  cd : c*d = A-1
  minus : u*a*c = N-1
  plus : v*b*d = N+1
  uv : u*v = K

namespace Split
variable {N A K : Int} (S : Split N A K)

def j : Int := S.v*S.b^2 - S.u*S.c^2
def h : Int := S.u*S.a^2 - S.v*S.d^2
def U : Int := S.j*S.u

include S in
theorem point : N^2-1=K*A*(A-1) := by
  calc
    _ = (N-1)*(N+1) := by grind
    _ = (S.u*S.a*S.c)*(S.v*S.b*S.d) := by rw [S.minus, S.plus]
    _ = (S.u*S.v)*(S.a*S.b)*(S.c*S.d) := by grind
    _ = _ := by rw [S.uv, S.ab, S.cd]

theorem signedFactor : S.h*S.j=K-4 := by
  calc
    _ = (S.u*S.v)*(S.a*S.b-S.c*S.d)^2-(S.v*S.b*S.d-S.u*S.a*S.c)^2 := by
      dsimp [h,j]; grind
    _ = _ := by rw [S.uv, S.ab, S.cd, S.plus, S.minus]; grind

theorem ja : S.j*S.a = S.v*S.b+2*S.c := by
  calc
    _ = S.v*S.b + S.v*S.b*(S.a*S.b-1)-S.c*(S.u*S.a*S.c) := by
      dsimp [j]; grind
    _ = S.v*S.b+S.c*(S.v*S.b*S.d-S.u*S.a*S.c) := by
      rw [S.ab, ← S.cd]; grind
    _ = _ := by rw [S.plus, S.minus]; grind

theorem jd : S.j*S.d = S.u*S.c+2*S.b := by
  calc
    _ = S.b*(S.v*S.b*S.d) - S.u*S.c*(S.c*S.d) := by dsimp [j]; grind
    _ = S.b*(S.v*S.b*S.d) - S.u*S.c*(S.a*S.b-1) := by rw [S.cd, S.ab]
    _ = S.u*S.c+S.b*(S.v*S.b*S.d-S.u*S.a*S.c) := by grind
    _ = _ := by rw [S.plus,S.minus]; grind

theorem signedTrace : S.U*S.a^2=K*A-2+2*N := by
  calc
    _ = (S.u*S.v)*(S.a*S.b)^2-(S.u*S.a*S.c)^2 := by dsimp [U,j]; grind
    _ = K*A^2-(N-1)^2 := by rw [S.uv, S.ab, S.minus]
    _ = _ := by have hp := S.point; grind

theorem xiTrace : trace K (xi A)=K*A-2 := by dsimp [trace,xi]; grind

include S in
theorem xiNorm : norm K (xi A)=N^2 := by
  have hp := S.point
  dsimp [norm,xi]
  grind

/-- a λ = ξ + N, without a division or a denominator assumption. -/
theorem affine : smul S.a (lam S.b S.u S.c) = ((xi A).1+N, (xi A).2) := by
  have ha := S.ab
  have hm := S.minus
  apply Prod.ext <;> dsimp [smul,lam,xi] <;> grind

/-- λ²=ju ξ in Z[α], coefficient by coefficient. -/
theorem square : squareCoeff K (lam S.b S.u S.c) = smul S.U (xi A) := by
  apply Prod.ext
  · change (S.b+S.u*S.c)^2-S.b^2=S.U*(A-1)
    calc
      _ = (S.u*S.c)*(S.u*S.c+2*S.b) := by grind
      _ = (S.u*S.c)*(S.j*S.d) := by rw [S.jd]
      _ = S.U*(S.c*S.d) := by dsimp [U]; grind
      _ = _ := by rw [S.cd]
  · change 2*(S.b+S.u*S.c)*S.b+(K-2)*S.b^2=S.U*A
    calc
      _ = (S.u*S.b)*(S.v*S.b+2*S.c) := by have huv := S.uv; grind
      _ = (S.u*S.b)*(S.j*S.a) := by rw [S.ja]
      _ = S.U*(S.a*S.b) := by dsimp [U]; grind
      _ = _ := by rw [S.ab]

theorem lambdaTrace : trace K (lam S.b S.u S.c)=K*S.b+2*S.u*S.c := by
  dsimp [trace,lam]; grind

theorem lambdaNorm : norm K (lam S.b S.u S.c)=N*S.U := by
  calc
    _ = (S.u*S.c)*S.u*(S.v*S.b+2*S.c)+S.j*S.u := by
      dsimp [norm,lam,j]; have huv := S.uv; grind
    _ = (S.u*S.c)*S.u*(S.j*S.a)+S.j*S.u := by rw [S.ja]
    _ = (S.u*S.a*S.c+1)*S.U := by dsimp [U]; grind
    _ = _ := by rw [S.minus]; grind

/-- Explicit monic equation with the prescribed (signed) norm, proving
integrality of the displayed generator without unique factorization or
any ideal-class input. -/
theorem monic : let z := lam S.b S.u S.c
    squareCoeff K z = ((K*S.b+2*S.u*S.c)*z.1 - N*S.U,
                        (K*S.b+2*S.u*S.c)*z.2) := by
  dsimp only
  rw [← S.lambdaTrace, ← S.lambdaNorm]
  exact charPoly K _

end Split

/-- The actual integral quadratic order with t² = (K−2)t−1. This need not be
the maximal order. No identification with the maximal order is used. -/
abbrev Order (K : ℤ) := QuadraticAlgebra ℤ (-1) (K-2)

def asOrder (K : ℤ) (z : Coeff) : Order K := ⟨z.1,z.2⟩

private theorem asOrder_sq (K : ℤ) (z : Coeff) :
    asOrder K (squareCoeff K z) = (asOrder K z)^2 := by
  apply QuadraticAlgebra.ext <;>
    simp [sq, asOrder, squareCoeff] <;> ring

private theorem asOrder_scale (K t : ℤ) (z : Coeff) :
    asOrder K (smul t z) = (QuadraticAlgebra.C t : Order K) * asOrder K z := by
  apply QuadraticAlgebra.ext <;> simp [smul,asOrder]

private theorem asOrder_norm (K : ℤ) (z : Coeff) :
    (asOrder K z).norm = norm K z := by
  rw [QuadraticAlgebra.norm_def]; dsimp [norm,asOrder]; ring

private theorem asOrder_trace (K : ℤ) (z : Coeff) :
    (asOrder K z).trace = trace K z := rfl

/-- The output certificate is verified in an integral quadratic algebra; its
square is an ordinary ring square and its norm and trace are Mathlib's. -/
structure OrderFacts {N A K : ℤ} (S : Split N A K) : Prop where
  factor : S.h*S.j=K-4
  tracePlus : S.U*S.a^2=K*A-2+2*N
  xiTrace : (asOrder K (xi A)).trace=K*A-2
  xiNorm : (asOrder K (xi A)).norm=N^2
  affine : (QuadraticAlgebra.C S.a : Order K)*asOrder K (lam S.b S.u S.c) =
    asOrder K (xi A)+QuadraticAlgebra.C N
  integral : IsIntegral ℤ (asOrder K (lam S.b S.u S.c))
  square : (asOrder K (lam S.b S.u S.c))^2=
    (QuadraticAlgebra.C S.U : Order K)*asOrder K (xi A)
  rootTrace : (asOrder K (lam S.b S.u S.c)).trace=K*S.b+2*S.u*S.c
  rootNorm : (asOrder K (lam S.b S.u S.c)).norm=N*S.U

theorem Split.orderFacts {N A K : ℤ} (S : Split N A K) : OrderFacts S := by
  refine ⟨S.signedFactor,S.signedTrace,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [asOrder_trace]; exact Split.xiTrace
  · rw [asOrder_norm]; exact S.xiNorm
  · rw [← asOrder_scale, S.affine]
    apply QuadraticAlgebra.ext <;> simp [asOrder]
  · apply QuadraticAlgebra.isIntegral_of_trace_mem_range_of_norm_mem_range
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  · rw [← asOrder_sq, S.square, asOrder_scale]
  · rw [asOrder_trace]; exact S.lambdaTrace
  · rw [asOrder_norm]; exact S.lambdaNorm

/-- Separate any positive factor from a product, assigning it across the
two columns and retaining the *exact* complementary product. This does
not require that the two columns be coprime (not even at 2). -/
private theorem extractPair {l r a q : ℕ} (ha : 0<a) (he : l*r=a*q) :
    ∃ a₁ a₂ l' r' : ℕ, a₁*a₂=a ∧ a₁*l'=l ∧ a₂*r'=r ∧ l'*r'=q := by
  obtain ⟨a₁,a₂,⟨l',hl⟩,⟨r',hr⟩,h⟩ := Nat.dvd_mul.mp (show a ∣ l*r from ⟨q, he⟩)
  refine ⟨a₁,a₂,l',r',h,hl.symm,hr.symm,Nat.mul_left_cancel ha ?_⟩
  calc
    a*(l'*r') = (a₁*l')*(a₂*r') := by rw [← h]; ac_rfl
    _ = l*r := by rw [←hl,←hr]
    _ = a*q := he

/-- An exact positive-natural point supplies a complete signed allocation
(including the 2-parts); the allocation is not an extra hypothesis. -/
theorem existsSplitOfExact {n A k : ℕ} (hn : 1<n) (ha : 1<A)
    (he : n^2-1=A*(A-1)*k) :
    ∃ S : Split (n : ℤ) (A : ℤ) (k : ℤ), 0<S.b ∧ 0≤S.u ∧ 0≤S.c := by
  have prod : (n-1)*(n+1)=A*((A-1)*k) := by
    calc
      _ = n^2-1 := by simpa [sq,Nat.mul_comm] using (Nat.mul_self_sub_mul_self_eq n 1).symm
      _ = _ := by rw [he, Nat.mul_assoc]
  obtain ⟨a,b,l,r,hab,hl,hr,hlr⟩ := extractPair (a:=A) (by omega) prod
  obtain ⟨c,d,u,v,hcd,hu,hv,huv⟩ := extractPair (a:=A-1) (by omega) hlr
  have hminus : u*a*c = n-1 := by rw [←hl,←hu]; ac_rfl
  have hplus : v*b*d = n+1 := by rw [←hr,←hv]; ac_rfl
  have hAi : ((A-1 : ℕ) : ℤ) = (A:ℤ)-1 := by omega
  have hni : ((n-1 : ℕ) : ℤ) = (n:ℤ)-1 := by omega
  have hb : 0<b := by
    apply Nat.pos_of_ne_zero
    intro h
    have hA : A = 0 := by simpa [h] using hab.symm
    omega
  let S : Split (n:ℤ) (A:ℤ) (k:ℤ) := {
    a:=a, b:=b, c:=c, d:=d, u:=u, v:=v,
    ab:=by exact_mod_cast hab,
    cd:=by rw [←hAi]; exact_mod_cast hcd,
    minus:=by rw [←hni]; exact_mod_cast hminus,
    plus:=by exact_mod_cast hplus,
    uv:=by exact_mod_cast huv }
  exact ⟨S, by dsimp [S]; exact_mod_cast hb, by dsimp [S]; positivity, by dsimp [S]; positivity⟩

/-- Equal by definition to the zero-inclusive finite-set count in
ALR-0001's `Ordowski224Corner.lean` (including its convention at n=0).
It is in its own namespace so the two files can also be imported together. -/
def actualCount (n : ℕ) : ℕ :=
  if n=0 then 1 else ((Finset.range n).image (fun i : ℕ => i^2 % n)).card

theorem actualCount_gt_one {n : ℕ} (hn : 1<n) : 1<actualCount n := by
  rw [actualCount,ite_eq_right (show n≠0 by omega),Finset.one_lt_card]
  refine ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩,
          1, Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hn, by simp [Nat.mod_eq_of_lt hn]⟩,
          by decide⟩

/-- At K>2, any real root of α²-(K-2)α+1 is positive. Therefore λ is
positive for *each* real root, with no choice of a single orientation. -/
theorem positiveAtRealRoots {N A K : ℤ} (S : Split N A K) (hK : 2<K)
    (hb : 0<S.b) (hu : 0≤S.u) (hc : 0≤S.c)
    (t : ℝ) (ht : t^2-((K : ℝ)-2)*t+1=0) :
    0 < (S.b : ℝ)+(S.u : ℝ)*(S.c : ℝ)+(S.b : ℝ)*t := by
  have hk : 0<(K : ℝ)-2 := sub_pos.mpr (by exact_mod_cast hK)
  have htpos : 0<t := by
    by_contra! hz
    nlinarith [sq_nonneg t, mul_nonpos_of_nonneg_of_nonpos hk.le hz]
  have bpos : 0<(S.b:ℝ) := by exact_mod_cast hb
  have unonneg : 0≤(S.u:ℝ) := by exact_mod_cast hu
  have cnonneg : 0≤(S.c:ℝ) := by exact_mod_cast hc
  positivity

/-- Original-quantifier interface: no bound on the number of different prime
factors or exponents, no sign allocation, splitting-at-2, or square-root
hypothesis. This produces a certificate, *not* a contradiction.

K is the very quotient witnessed by the full divisibility. Positivity of λ
at every real root is asserted when K>2; no class group theorem is assumed. -/
theorem actualCountCertificate (n : ℕ) (hn : 1<n)
    (hd : actualCount n*(actualCount n-1) ∣ n^2-1) :
    ∃ k : ℕ, n^2-1=actualCount n*(actualCount n-1)*k ∧
    ∃ S : Split (n:ℤ) (actualCount n:ℤ) (k:ℤ), OrderFacts S ∧
      (2<(k:ℤ) → ∀ t : ℝ, t^2-((k:ℤ)-2)*t+1=0 →
           0<(S.b:ℝ)+(S.u:ℝ)*(S.c:ℝ)+(S.b:ℝ)*t) := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨S,hb,hu,hc⟩ := existsSplitOfExact hn (actualCount_gt_one hn) hk
  exact ⟨k,hk,S,S.orderFacts,fun hk' t ht => positiveAtRealRoots S hk' hb hu hc t ht⟩

end Ordowski224.OrientedSigned

#print axioms Ordowski224.OrientedSigned.Split.point
#print axioms Ordowski224.OrientedSigned.Split.signedFactor
#print axioms Ordowski224.OrientedSigned.Split.signedTrace
#print axioms Ordowski224.OrientedSigned.Split.xiNorm
#print axioms Ordowski224.OrientedSigned.Split.affine
#print axioms Ordowski224.OrientedSigned.Split.square
#print axioms Ordowski224.OrientedSigned.Split.lambdaNorm
#print axioms Ordowski224.OrientedSigned.Split.monic

#print axioms Ordowski224.OrientedSigned.actualCountCertificate
