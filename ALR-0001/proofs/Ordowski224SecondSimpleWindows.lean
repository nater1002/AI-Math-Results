import Ordowski224
import Ordowski224Quotient337

set_option autoImplicit false

namespace Ordowski224.PellCertificate

private theorem count_le {n : ℕ} (hn : 0 < n) : residueCount n ≤ n := by
  rw [residueCount, ite_eq_right hn.ne']
  exact Finset.card_image_le.trans (by simp)

private theorem second_count_product {p q r s a c d n : ℕ}
    (hform : n = p^a*q*r^c*s^d) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    residueCount n = residueCount (p^a)*residueCount q*residueCount (r^c)*residueCount (s^d) := by
  let _ : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : NeZero (r^c) := ⟨pow_ne_zero _ hr.ne_zero⟩
  let _ : NeZero (s^d) := ⟨pow_ne_zero _ hs.ne_zero⟩
  have h₁ : (p^a).Coprime q := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left a
  have h₂ : (p^a*q).Coprime (r^c) :=
    ((((Nat.coprime_primes hp hr).mpr (by omega)).pow_left a).mul_left
      ((Nat.coprime_primes hq hr).mpr (by omega))).pow_right c
  have h₃ : (p^a*q*r^c).Coprime (s^d) :=
    (((((Nat.coprime_primes hp hs).mpr (by omega)).pow_left a).mul_left
      ((Nat.coprime_primes hq hs).mpr (by omega))).mul_left
      (((Nat.coprime_primes hr hs).mpr (by omega)).pow_left c)).pow_right d
  rw [hform, residueCount_mul h₃, residueCount_mul h₂, residueCount_mul h₁]

private theorem upper_last_correction {s : ℚ} (hs : 2 < s) :
    (1+1/s)*(1+1/s^2) ≤ 1+1/(s-2) := by
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s-2 := by linarith
  have he : (1+1/(s-2))-(1+1/s)*(1+1/s^2) =
      (s^2+s+2)/(s^3*(s-2)) := by field_simp; ring
  rw [← sub_nonneg, he]
  positivity

theorem second_simple_337_windows {p q r s a c d n : ℕ}
    (hform : n = p^a*q*r^c*s^d) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp2 : p ≠ 2) (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 2 ≤ a) (hc : 2 ≤ c)
    (hd : 2 ≤ d) (heq : n^2-1 = 337*residueCount n*(residueCount n-1)) :
    let U := FirstScale p a
    let T := U*((q:ℚ)/((q:ℚ)+1))
    T^2 < 337 ∧ 337 < (U*(1+1/(q:ℚ)))^2 ∧ 337 < (T*(1+1/(r:ℚ))^2)^2 := by
  dsimp only
  let U := FirstScale p a
  let T := U*((q:ℚ)/((q:ℚ)+1))
  let R := PowerRatio r c
  let S := PowerRatio s d
  let A := (residueCount n:ℚ)
  change T^2 < 337 ∧ 337 < (U*(1+1/(q:ℚ)))^2 ∧ 337 < (T*(1+1/(r:ℚ))^2)^2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq0 : (0:ℚ) < q := by exact_mod_cast hq.pos
  have hr0 : (0:ℚ) < r := by exact_mod_cast hr.pos
  have hs0 : (0:ℚ) < s := by exact_mod_cast hs.pos
  have hr3 : 3 ≤ r := by omega
  have hs3 : 3 ≤ s := by omega
  have hs2 : (2:ℚ) < s := by exact_mod_cast (show 2 < s by omega)
  have hqodd := hq.odd_of_ne_two (by omega)
  have hrodd := hr.odd_of_ne_two (by omega)
  have hsodd := hs.odd_of_ne_two (by omega)
  have hsr : (r:ℚ) ≤ (s:ℚ)-2 := by
    obtain ⟨i,hi⟩ := hrodd
    obtain ⟨j,hj⟩ := hsodd
    have h : r+2 ≤ s := by omega
    have h' : (r:ℚ)+2 ≤ (s:ℚ) := by exact_mod_cast h
    linarith
  have hrq : (q:ℚ) ≤ r := by exact_mod_cast hqr.le
  have hbR := powerRatio_bounds hr hrodd hr3 hc
  have hbS := powerRatio_bounds hs hsodd hs3 hd
  have hU : 0 < U := by
    dsimp [U,FirstScale]
    have h := (powerRatio_bounds hp (hp.odd_of_ne_two hp2) hp3 ha).1
    linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hR : 1 < R := hbR.1
  have hS : 1 < S := hbS.1
  have hqCount : (2:ℚ)*(residueCount q:ℚ) = (q:ℚ)+1 := by
    exact_mod_cast (show 2*residueCount q = q+1 by
      rw [residueCount_odd_prime hq hqodd]
      obtain ⟨i,hi⟩ := hqodd
      omega)
  have hCp : (0:ℚ) < residueCount (p^a) := by exact_mod_cast residueCount_pos (p^a)
  have hCr : (0:ℚ) < residueCount (r^c) := by exact_mod_cast residueCount_pos (r^c)
  have hCs : (0:ℚ) < residueCount (s^d) := by exact_mod_cast residueCount_pos (s^d)
  have hCn := second_count_product hform hp hq hr hs hpq hqr hrs
  have hratio : (n:ℚ)/A = T*R*S := by
    dsimp [A,T,U,FirstScale,R,S,PowerRatio]
    rw [hCn,hform]
    push_cast
    rw [show (residueCount q:ℚ) = ((q:ℚ)+1)/2 by linarith]
    field_simp
    ring
  have hAc : 2*residueCount (s^d) ≤ residueCount n := by
    rw [hCn]
    have hqA : 2 ≤ residueCount q := by rw [residueCount_odd_prime hq hqodd]; omega
    have hleft : 2 ≤ residueCount (p^a)*residueCount q := by
      simpa using Nat.mul_le_mul (residueCount_pos (p^a)) hqA
    have hright : 2 ≤ residueCount (p^a)*residueCount q*residueCount (r^c) := by
      simpa using Nat.mul_le_mul hleft (residueCount_pos (r^c))
    exact Nat.mul_le_mul_right _ hright
  have hAc' : (2:ℚ)*(residueCount (s^d):ℚ) ≤ A := by dsimp [A]; exact_mod_cast hAc
  have hA : 1 < A := by
    have h : (1:ℚ) ≤ residueCount (s^d) := by exact_mod_cast residueCount_pos (s^d)
    linarith
  have hn : 0 < n := by
    rw [hform]
    exact mul_pos (mul_pos (mul_pos (pow_pos hp.pos _) hq.pos) (pow_pos hr.pos _)) (pow_pos hs.pos _)
  have hle : A ≤ (n:ℚ) := by dsimp [A]; exact_mod_cast count_le hn
  have hnp : 0 < (n:ℚ) := by exact_mod_cast hn
  have hN : A < (n:ℚ)^2 := by
    have ht := mul_pos (sub_pos.mpr (hA.trans_le hle)) hnp
    nlinarith only [hle, ht]
  have hsn : 1 ≤ n^2 := by nlinarith
  have hsa : 1 ≤ residueCount n := residueCount_pos n
  have hcast := congrArg (fun x : ℕ => (x:ℚ)) heq
  push_cast [Nat.cast_sub hsn, Nat.cast_sub hsa] at hcast
  have hw := quotient_ratio_bounds hA hN (show (n:ℚ)^2-1 = 337*A*(A-1) from hcast)
  have hTb : T ≤ (n:ℚ)/A := by
    rw [hratio]
    calc
      T = T*1*1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hR.le hT.le) hS.le (by norm_num) (by positivity)
  have hlo : T^2 < 337 := (pow_le_pow_left₀ hT.le hTb 2).trans_lt hw.1
  have hboundA : (s:ℚ)^2 ≤ 2*(A-1) := by
    have hcount := powerRatio_two_count hs hsodd hs3 hd
    nlinarith only [hcount,hAc',sq_nonneg ((s:ℚ)-1)]
  have hcorr := add_le_add_right (one_div_le_one_div_of_le (by positivity : 0 < (s:ℚ)^2)
    hboundA) 1
  have hSR : S*(1+1/(2*(A-1))) ≤ 1+1/(r:ℚ) := by
    have hlim := mul_le_mul hbS.2.le hcorr (by positivity) (by positivity)
    have hsR := add_le_add_right (one_div_le_one_div_of_le hr0 hsr) 1
    exact (hlim.trans (upper_last_correction hs2)).trans hsR
  have hTr : (n:ℚ)/A*(1+1/(2*(A-1))) ≤ T*(1+1/(r:ℚ))^2 := by
    rw [hratio,mul_assoc (T*R)]
    calc
      _ ≤ (T*R)*(1+1/(r:ℚ)) := mul_le_mul_of_nonneg_left hSR (mul_nonneg hT.le ((by norm_num : (0:ℚ) ≤ 1).trans hR.le))
      _ ≤ (T*(1+1/(r:ℚ)))*(1+1/(r:ℚ)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbR.2.le hT.le) (by positivity)
      _ = _ := by ring
  have hQ : T*(1+1/(r:ℚ))^2 ≤ U*(1+1/(q:ℚ)) := by
    have ih := add_le_add_right (one_div_le_one_div_of_le hq0 hrq) 1
    have ih2 := pow_le_pow_left₀ (show 0 ≤ 1+1/(r:ℚ) by positivity) ih 2
    calc
      _ ≤ T*(1+1/(q:ℚ))^2 := mul_le_mul_of_nonneg_left ih2 hT.le
      _ = _ := by dsimp [T]; field_simp
  have hwind := hw.2.trans_le (pow_le_pow_left₀
    (by rw [hratio]; positivity : 0 ≤ (n:ℚ)/A*(1+1/(2*(A-1)))) hTr 2)
  exact ⟨hlo,hwind.trans_le (pow_le_pow_left₀ (by positivity) hQ 2),hwind⟩

#print axioms second_simple_337_windows

end Ordowski224.PellCertificate
