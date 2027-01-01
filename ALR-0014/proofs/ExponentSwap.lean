import ExponentSwapRow

/-! # Quantitative rearrangement of the full real quotient
There is no divisibility assumption here. The fixed complementary cofactor
is arbitrary positive and coprime to the displayed distinct odd primes.
-/
open scoped BigOperators Classical
namespace Ordowski.Rearrange
open Ordowski224
noncomputable section

def swapMass (p q a len : ℕ) : ℝ :=
  ∑ i∈Finset.range len, ((1/(p:ℝ))^(a+i)-(1/(q:ℝ))^(a+i))

theorem row_total {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q)
    (hpq : p<q) (a len : ℕ) (ha : 0<a) :
    let d := (Real.log (row p (a+len))-Real.log (row p a))-
             (Real.log (row q (a+len))-Real.log (row q a))
    swapMass p q a len / 16 ≤ d ∧ d ≤ 2*swapMass p q a len := by
  induction len with
  | zero => simp [swapMass]
  | succ l ih =>
    obtain ⟨lo,hi⟩ := actual_row_step hp hq hop hoq hpq (a+l-1)
    dsimp only at lo hi ih ⊢
    rw [show a+l-1+1=a+l by omega,show a+l-1+2=a+l.succ by omega] at lo hi
    have hs : swapMass p q a (l+1)=swapMass p q a l +
      ((1/(p:ℝ))^(a+l)-(1/(q:ℝ))^(a+l)) := Finset.sum_range_succ _ _
    rw [hs]
    constructor <;> linarith only [lo,hi,ih.1,ih.2]

theorem swapMass_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (a len : ℕ) (ha : 0<a) (hl : 0<len) : 0<swapMass p q a len := by
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have qq : (0:ℝ)<q := by exact_mod_cast hq.pos
  have pq : 1/(q:ℝ)<1/(p:ℝ) := one_div_lt_one_div_of_lt pp (by exact_mod_cast hpq)
  have term (j : ℕ) : 0 < (1/(p:ℝ))^(a+j)-(1/(q:ℝ))^(a+j) :=
    sub_pos.mpr (pow_lt_pow_left₀ pq (by positivity) (by omega))
  exact Finset.sum_pos (fun i _ => term i) ⟨0,Finset.mem_range.mpr hl⟩

def mixedInput (M p q e f : ℕ) : ℕ := M*p^e*q^f
def rho (n : ℕ) : ℝ := (n:ℝ)/(residueCount n:ℝ)
def quotient (n : ℕ) : ℝ := ((n:ℝ)^2-1)/((residueCount n:ℝ)*((residueCount n:ℝ)-1))
def correction (n s : ℝ) : ℝ := (n^2-1)/(n^2-s*n)

theorem input_density {M p q : ℕ} (hM : 0<M) (hp : p.Prime) (hq : q.Prime)
    (hP : M.Coprime p) (hQ : M.Coprime q) (hpq : p≠q) (a b : ℕ) :
    rho (mixedInput M p q a b) = rho M*row p a*row q b := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let _ : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (q^b) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let _ : NeZero (M*p^a) := ⟨Nat.mul_ne_zero hM.ne' (pow_ne_zero _ hp.ne_zero)⟩
  have hPQ := (Nat.coprime_primes hp hq).mpr hpq
  unfold rho mixedInput row
  rw [residueCount_mul ((hQ.pow_right b).mul_left (hPQ.pow a b)),residueCount_mul (hP.pow_right a)]
  push_cast
  ring

theorem log_input_density {M p q : ℕ} (hM : 0<M) (hp : p.Prime) (hq : q.Prime)
    (hP : M.Coprime p) (hQ : M.Coprime q) (hpq : p≠q) (a b : ℕ) :
    Real.log (rho (mixedInput M p q a b)) = Real.log (rho M)+Real.log (row p a)+Real.log (row q b) := by
  have hm : 0<rho M := div_pos (by exact_mod_cast hM) (by exact_mod_cast residueCount_pos M)
  rw [input_density hM hp hq hP hQ hpq,Real.log_mul (mul_pos hm (row_pos hp _)).ne' (row_pos hq _).ne',
      Real.log_mul hm.ne' (row_pos hp _).ne']

theorem count_bounds {n : ℕ} (hn : 1<n) : 2≤residueCount n ∧ residueCount n≤n := by
  have nz : n≠0 := by omega
  simp only [residueCount,nz,↓reduceIte]
  refine ⟨Finset.one_lt_card.mpr ?_,Finset.card_image_le.trans_eq (Finset.card_range _)⟩
  exact ⟨0,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩,
         1,Finset.mem_image.mpr ⟨1,Finset.mem_range.mpr hn,by simp [Nat.mod_eq_of_lt hn]⟩,by decide⟩

theorem rho_region {n : ℕ} (hn : 1<n) : 1≤rho n ∧ rho n<(n:ℝ) := by
  obtain ⟨ha,han⟩:=count_bounds hn
  have cp : (0:ℝ)<residueCount n := by exact_mod_cast residueCount_pos _
  have hN : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  unfold rho
  exact ⟨(one_le_div cp).mpr (by exact_mod_cast han),
        (div_lt_iff₀ cp).mpr (by nlinarith only [mul_lt_mul_of_pos_left (show (1:ℝ)<residueCount n by exact_mod_cast ha) hN])⟩

private theorem corr_mono {n m s t : ℝ} (hs : 1≤s) (ht : s≤t) (htn : t<n) (hnm : n≤m) :
    correction m s ≤ correction n t := by
  have nn : 1<n := lt_of_le_of_lt (hs.trans ht) htn
  have mm : 1<m := nn.trans_le hnm
  have np : 0<n := by linarith
  have mp : 0<m := by linarith
  have d1 : 0<n^2-t*n := by nlinarith only [mul_pos np (sub_pos.mpr htn)]
  have d2 : 0<m^2-t*m := by nlinarith only [mul_pos mp (sub_pos.mpr (htn.trans_le hnm))]
  have d3 : 0<m^2-s*m := by nlinarith only [mul_pos mp (sub_pos.mpr ((ht.trans_lt htn).trans_le hnm))]
  have hLo : correction m s ≤ correction m t := by
    unfold correction
    apply (div_le_div_iff₀ d3 d2).mpr
    nlinarith only [mul_nonneg (show 0 ≤ m^2-1 by nlinarith only [mul_pos (sub_pos.mpr mm) (show 0<m+1 by linarith)])
       (mul_nonneg (sub_nonneg.mpr ht) mp.le)]
  apply hLo.trans
  unfold correction
  apply (div_le_div_iff₀ d2 d1).mpr
  have price : 0≤t*n*m+t-n-m := by
    have h:=mul_nonneg (sub_nonneg.mpr (hs.trans ht)) (show 0≤n*m+1 by positivity)
    have h':=mul_nonneg (sub_nonneg.mpr nn.le) (sub_nonneg.mpr mm.le)
    linarith only [h,h']
  nlinarith only [mul_nonneg (sub_nonneg.mpr hnm) price]

theorem quotient_factors {n : ℕ} (hn : 1<n) :
    quotient n = (rho n)^2 * correction n (rho n) := by
  have an : (0:ℝ)<residueCount n := by exact_mod_cast residueCount_pos _
  have nn : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have rr := rho_region hn
  have d : (0:ℝ)<(n:ℝ)^2-rho n*n := by nlinarith only [mul_pos nn (sub_pos.mpr rr.2)]
  have a1 : (0:ℝ)<(residueCount n:ℝ)-1 := by
    have aa:(2:ℝ)≤residueCount n := by exact_mod_cast (count_bounds hn).1
    linarith
  unfold quotient correction
  field_simp [d.ne',a1.ne',an.ne']
  unfold rho
  field_simp

theorem corr_at {n : ℕ} (hn : 1<n) :
    1 ≤ correction n (rho n) ∧
    correction n (rho n) ≤ 1+1/((residueCount n:ℝ)-1) := by
  obtain ⟨r1,r2⟩:=rho_region hn
  have np : (1:ℝ)<n := by exact_mod_cast hn
  have nn : (0:ℝ)<n := by linarith
  have d : (0:ℝ)<(n:ℝ)^2-rho n*n := by nlinarith only [mul_pos nn (sub_pos.mpr r2)]
  have ca : (1:ℝ)<residueCount n := by exact_mod_cast (count_bounds hn).1
  unfold correction
  constructor
  · apply (one_le_div d).mpr
    nlinarith only [mul_le_mul_of_nonneg_right r1 nn.le,np.le]
  · apply (div_le_iff₀ d).mpr
    have rr : rho n * (residueCount n:ℝ) = n := by unfold rho; field_simp
    field_simp [sub_ne_zero.mpr ca.ne']
    nlinarith only [ca, congrArg (fun x:ℝ => x*(n:ℝ)) rr]

private theorem mixed_gt {M p q : ℕ} (hM : 0<M) (hp : p.Prime) (hq : q.Prime)
    (a b : ℕ) (hb : 0<b) : 1<mixedInput M p q a b := by
  have hpos := Nat.mul_pos hM (pow_pos hp.pos a)
  exact (Nat.one_lt_pow hb.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_left _ hpos)

private theorem swapped_input_lt {M p q : ℕ} (hM : 0<M) (hp : p.Prime) (hq : q.Prime)
    (hpq : p<q) (a l : ℕ) (hl : 0<l) :
    mixedInput M p q (a+l) a < mixedInput M p q a (a+l) := by
  unfold mixedInput
  rw [pow_add,pow_add]
  have pq : p^l<q^l := Nat.pow_lt_pow_left hpq hl.ne'
  have h := Nat.mul_lt_mul_of_pos_left pq (Nat.mul_pos (Nat.mul_pos hM (pow_pos hp.pos a)) (pow_pos hq.pos a))
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

/-- Genuine strict rearrangement, plus the quantitative logarithmic bounds.
The real quotient is compared before asking whether either quotient is integral. -/
theorem true_swap {M p q : ℕ} (hM : 0<M) (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hP : M.Coprime p) (hQ : M.Coprime q) (hpq : p<q)
    (a len : ℕ) (ha : 0<a) (hl : 0<len) :
    let nH := mixedInput M p q (a+len) a
    let nL := mixedInput M p q a (a+len)
    quotient nL < quotient nH ∧
    swapMass p q a len/8 ≤ Real.log (quotient nH/quotient nL) ∧
      Real.log (quotient nH/quotient nL) ≤ 4*swapMass p q a len + 1/((residueCount nH:ℝ)-1) := by
  let H := mixedInput M p q (a+len) a
  let L := mixedInput M p q a (a+len)
  change quotient L<quotient H ∧ _ ∧ _
  have hH : 1<H := mixed_gt hM hp hq _ _ ha
  have hL : 1<L := mixed_gt hM hp hq _ _ (by omega)
  have hHL : (H:ℝ)<L := by exact_mod_cast swapped_input_lt hM hp hq hpq a len hl
  have ppos := swapMass_pos hp hq hpq a len ha hl
  have lrH := log_input_density hM hp hq hP hQ hpq.ne (a+len) a
  have lrL := log_input_density hM hp hq hP hQ hpq.ne a (a+len)
  change Real.log (rho H)=_ at lrH
  change Real.log (rho L)=_ at lrL
  have localPair:=row_total hp hq hop hoq hpq a len ha
  dsimp only at localPair
  have rB : swapMass p q a len/16 ≤ Real.log (rho H)-Real.log (rho L) ∧
      Real.log (rho H)-Real.log (rho L) ≤ 2*swapMass p q a len :=
    ⟨by linarith only [lrH,lrL,localPair.1],by linarith only [lrH,lrL,localPair.2]⟩
  have rh:=rho_region hH
  have rl:=rho_region hL
  have rHpos : 0<rho H := by linarith
  have rLpos : 0<rho L := by linarith
  have rLH : rho L < rho H := (Real.log_lt_log_iff rLpos rHpos).mp (by linarith only [rB.1,ppos])
  have cH:=corr_at hH
  have cL:=corr_at hL
  have cHpos : 0<correction H (rho H) := by linarith
  have cLpos : 0<correction L (rho L) := by linarith
  have cLH := corr_mono rl.1 rLH.le rh.2 hHL.le
  have logLH:=Real.log_le_log cLpos cLH
  have loL:=Real.log_nonneg cL.1
  have hiH:= (Real.log_le_sub_one_of_pos cHpos).trans (sub_le_sub_right cH.2 1)
  have qLog (n : ℕ) (hn : 1<n) :
      0<quotient n ∧ Real.log (quotient n)=2*Real.log (rho n)+Real.log (correction n (rho n)) := by
    have hr := (rho_region hn).1
    have hc := (corr_at hn).1
    have cp : 0<correction n (rho n) := by linarith
    have rp : 0<rho n := by linarith
    rw [quotient_factors hn,Real.log_mul (pow_pos rp _).ne' cp.ne',Real.log_pow]
    norm_num
    positivity
  have hh:=qLog H hH
  have ll:=qLog L hL
  have low : swapMass p q a len/8 ≤ Real.log (quotient H/quotient L) := by
    rw [Real.log_div hh.1.ne' ll.1.ne',hh.2,ll.2]
    linarith only [rB.1,logLH]
  have hqLH : quotient L<quotient H := (Real.log_lt_log_iff ll.1 hh.1).mp (by
    rw [Real.log_div hh.1.ne' ll.1.ne'] at low
    linarith only [low,ppos])
  refine ⟨hqLH,low,?_⟩
  change Real.log (quotient H/quotient L) ≤ _
  rw [Real.log_div hh.1.ne' ll.1.ne',hh.2,ll.2]
  linarith only [rB.2,hiH,loL]

#print axioms true_swap
end
end Ordowski.Rearrange
