import Ordowski224R3OneCert0
import Ordowski224R3OneCert20
import Ordowski224R3OneCert40
import Ordowski224R3OneCert60
import Ordowski224R3OneCert80
import Ordowski224R3OneCert100
import Ordowski224R3OneCert120
import Ordowski224R3OneCert140
import Ordowski224R3OneCert160
import Ordowski224R3OneCert180
import Ordowski224R3OneCert200
import Ordowski224R3OneCert220
import Ordowski224R3OneCert240
/-!
Adapted from Left to Solve / open-math-agents PR #140271, head 086c7588160c2566e23f4694d17bdbed6b32bced, author claude, 2026-11-30.
Apache License 2.0; see references/lefttosolve-apache-2.0.txt.
Modifications: assemble verified packet references and three branches; adapted terminal statement only.
-/
namespace Ordowski224.R3ExtOne
namespace A224Leaf
lemma vOf {j : ℕ} (h : check (P j) (hdr j).1 (hdr j).2 [] = true) : Valid (hdr j).1 (hdr j).2 :=
  fun x0 x1 x2 E k c => sound [] trivial (P j) _ _ x0 x1 x2 E k h c

noncomputable def K : List (St × List ℕ) := [hdr 0,hdr 1,hdr 2,hdr 3,hdr 4,hdr 5,hdr 6,hdr 7,hdr 8,hdr 9,hdr 10,hdr 11,hdr 12,hdr 13,hdr 14,hdr 15,hdr 16,hdr 17,hdr 18,hdr 19,hdr 20,hdr 21,hdr 22,hdr 23,hdr 24,hdr 25,hdr 26,hdr 27,hdr 28,hdr 29,hdr 30,hdr 31,hdr 32,hdr 33,hdr 34,hdr 35,hdr 36,hdr 37,hdr 38,hdr 39,hdr 40,hdr 41,hdr 42,hdr 43,hdr 44,hdr 45,hdr 46,hdr 47,hdr 48,hdr 49,hdr 50,hdr 51,hdr 52,hdr 53,hdr 54,hdr 55,hdr 56,hdr 57,hdr 58,hdr 59,hdr 60,hdr 61,hdr 62,hdr 63,hdr 64,hdr 65,hdr 66,hdr 67,hdr 68,hdr 69,hdr 70,hdr 71,hdr 72,hdr 73,hdr 74,hdr 75,hdr 76,hdr 77,hdr 78,hdr 79,hdr 80,hdr 81,hdr 82,hdr 83,hdr 84,hdr 85,hdr 86,hdr 87,hdr 88,hdr 89,hdr 90,hdr 91,hdr 92,hdr 93,hdr 94,hdr 95,hdr 96,hdr 97,hdr 98,hdr 99,hdr 100,hdr 101,hdr 102,hdr 103,hdr 104,hdr 105,hdr 106,hdr 107,hdr 108,hdr 109,hdr 110,hdr 111,hdr 112,hdr 113,hdr 114,hdr 115,hdr 116,hdr 117,hdr 118,hdr 119,hdr 120,hdr 121,hdr 122,hdr 123,hdr 124,hdr 125,hdr 126,hdr 127,hdr 128,hdr 129,hdr 130,hdr 131,hdr 132,hdr 133,hdr 134,hdr 135,hdr 136,hdr 137,hdr 138,hdr 139,hdr 140,hdr 141,hdr 142,hdr 143,hdr 144,hdr 145,hdr 146,hdr 147,hdr 148,hdr 149,hdr 150,hdr 151,hdr 152,hdr 153,hdr 154,hdr 155,hdr 156,hdr 157,hdr 158,hdr 159,hdr 160,hdr 161,hdr 162,hdr 163,hdr 164,hdr 165,hdr 166,hdr 167,hdr 168,hdr 169,hdr 170,hdr 171,hdr 172,hdr 173,hdr 174,hdr 175,hdr 176,hdr 177,hdr 178,hdr 179,hdr 180,hdr 181,hdr 182,hdr 183,hdr 184,hdr 185,hdr 186,hdr 187,hdr 188,hdr 189,hdr 190,hdr 191,hdr 192,hdr 193,hdr 194,hdr 195,hdr 196,hdr 197,hdr 198,hdr 199,hdr 200,hdr 201,hdr 202,hdr 203,hdr 204,hdr 205,hdr 206,hdr 207,hdr 208,hdr 209,hdr 210,hdr 211,hdr 212,hdr 213,hdr 214,hdr 215,hdr 216,hdr 217,hdr 218,hdr 219,hdr 220,hdr 221,hdr 222,hdr 223,hdr 224,hdr 225,hdr 226,hdr 227,hdr 228,hdr 229,hdr 230,hdr 231,hdr 232,hdr 233,hdr 234,hdr 235,hdr 236,hdr 237,hdr 238,hdr 239,hdr 240,hdr 241,hdr 242]
theorem kv : AllValid K := ⟨vOf pc0,vOf pc1,vOf pc2,vOf pc3,vOf pc4,vOf pc5,vOf pc6,vOf pc7,vOf pc8,vOf pc9,vOf pc10,vOf pc11,vOf pc12,vOf pc13,vOf pc14,vOf pc15,vOf pc16,vOf pc17,vOf pc18,vOf pc19,vOf pc20,vOf pc21,vOf pc22,vOf pc23,vOf pc24,vOf pc25,vOf pc26,vOf pc27,vOf pc28,vOf pc29,vOf pc30,vOf pc31,vOf pc32,vOf pc33,vOf pc34,vOf pc35,vOf pc36,vOf pc37,vOf pc38,vOf pc39,vOf pc40,vOf pc41,vOf pc42,vOf pc43,vOf pc44,vOf pc45,vOf pc46,vOf pc47,vOf pc48,vOf pc49,vOf pc50,vOf pc51,vOf pc52,vOf pc53,vOf pc54,vOf pc55,vOf pc56,vOf pc57,vOf pc58,vOf pc59,vOf pc60,vOf pc61,vOf pc62,vOf pc63,vOf pc64,vOf pc65,vOf pc66,vOf pc67,vOf pc68,vOf pc69,vOf pc70,vOf pc71,vOf pc72,vOf pc73,vOf pc74,vOf pc75,vOf pc76,vOf pc77,vOf pc78,vOf pc79,vOf pc80,vOf pc81,vOf pc82,vOf pc83,vOf pc84,vOf pc85,vOf pc86,vOf pc87,vOf pc88,vOf pc89,vOf pc90,vOf pc91,vOf pc92,vOf pc93,vOf pc94,vOf pc95,vOf pc96,vOf pc97,vOf pc98,vOf pc99,vOf pc100,vOf pc101,vOf pc102,vOf pc103,vOf pc104,vOf pc105,vOf pc106,vOf pc107,vOf pc108,vOf pc109,vOf pc110,vOf pc111,vOf pc112,vOf pc113,vOf pc114,vOf pc115,vOf pc116,vOf pc117,vOf pc118,vOf pc119,vOf pc120,vOf pc121,vOf pc122,vOf pc123,vOf pc124,vOf pc125,vOf pc126,vOf pc127,vOf pc128,vOf pc129,vOf pc130,vOf pc131,vOf pc132,vOf pc133,vOf pc134,vOf pc135,vOf pc136,vOf pc137,vOf pc138,vOf pc139,vOf pc140,vOf pc141,vOf pc142,vOf pc143,vOf pc144,vOf pc145,vOf pc146,vOf pc147,vOf pc148,vOf pc149,vOf pc150,vOf pc151,vOf pc152,vOf pc153,vOf pc154,vOf pc155,vOf pc156,vOf pc157,vOf pc158,vOf pc159,vOf pc160,vOf pc161,vOf pc162,vOf pc163,vOf pc164,vOf pc165,vOf pc166,vOf pc167,vOf pc168,vOf pc169,vOf pc170,vOf pc171,vOf pc172,vOf pc173,vOf pc174,vOf pc175,vOf pc176,vOf pc177,vOf pc178,vOf pc179,vOf pc180,vOf pc181,vOf pc182,vOf pc183,vOf pc184,vOf pc185,vOf pc186,vOf pc187,vOf pc188,vOf pc189,vOf pc190,vOf pc191,vOf pc192,vOf pc193,vOf pc194,vOf pc195,vOf pc196,vOf pc197,vOf pc198,vOf pc199,vOf pc200,vOf pc201,vOf pc202,vOf pc203,vOf pc204,vOf pc205,vOf pc206,vOf pc207,vOf pc208,vOf pc209,vOf pc210,vOf pc211,vOf pc212,vOf pc213,vOf pc214,vOf pc215,vOf pc216,vOf pc217,vOf pc218,vOf pc219,vOf pc220,vOf pc221,vOf pc222,vOf pc223,vOf pc224,vOf pc225,vOf pc226,vOf pc227,vOf pc228,vOf pc229,vOf pc230,vOf pc231,vOf pc232,vOf pc233,vOf pc234,vOf pc235,vOf pc236,vOf pc237,vOf pc238,vOf pc239,vOf pc240,vOf pc241,vOf pc242,trivial⟩


def st0 : St := ⟨3, 8191, 3, 0, 3, 0, 0, 2, 0⟩
def st1 : St := ⟨3, 8191, 3, 0, 3, 0, 1, 2, 0⟩
def st2 : St := ⟨3, 8191, 3, 0, 3, 0, 2, 2, 0⟩

noncomputable def root0 : Cert :=
  match dec tT dT bT wT 200 st0 ⟨1, chT0⟩ with
  | some (c, _) => c
  | none => .sk

set_option maxHeartbeats 0 in
theorem checked0 : check root0 st0 [] K = true := by decide +kernel

noncomputable def root1 : Cert :=
  match dec tT dT bT wT 200 st1 ⟨1, chT1⟩ with
  | some (c, _) => c
  | none => .sk

set_option maxHeartbeats 0 in
theorem checked1 : check root1 st1 [] K = true := by decide +kernel

noncomputable def root2 : Cert :=
  match dec tT dT bT wT 200 st2 ⟨1, chT2⟩ with
  | some (c, _) => c
  | none => .sk

set_option maxHeartbeats 0 in
theorem checked2 : check root2 st2 [] K = true := by decide +kernel

lemma C_eq (x e : ℕ) : x*x^e + cc x e = (x+1)*cnt x e := (cnt_mul x e).symm

lemma cancelEq (A L N k : ℕ) (hA : 0 < A)
    (h : (8*A)^2*(N^2-1) = k*(A*L)*(A*L-8*A)) :
    64*(N^2-1) = k*L*(L-8) := by
  rw [show 8*A=A*8 by ring, ←Nat.mul_sub_left_distrib] at h
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hA 2 : 0 < A^2)
  linear_combination (norm := ring) h


lemma finish {st : St} {c : Cert} (hc : check c st [] K = true) (big : ℕ) (hbig : st.big = big)
    (hst : st.a0 = 3 ∧ st.b0 = 8191 ∧ st.a1 = 3 ∧ st.b1 = 0 ∧ st.a2 = 3 ∧ st.b2 = 0 ∧ st.e0 = 2 ∧ st.e1 = 0)
    (hb3 : big < 3) {p q r E k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hp8 : p < 8192) (hE : 2 ≤ E)
    (hk : 25 < k) (hk2 : k < 214) (hs : ¬IsSquare k)
    (heq : 64*((NN big E p q r)^2-1) = k*(LL big E p q r)*((LL big E p q r)-8)) : False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hst
  refine sound K kv c st [] p q r E k hc ?_
  subst hbig
  exact { p0 := hp, p1 := hq, p2 := hr, h3 := hp3, h01 := hpq, h12 := hqr,
          hold := ⟨⟨by omega, Or.inr (by omega)⟩, ⟨by omega, Or.inl h4⟩, ⟨by omega, Or.inl h6⟩,
                   ⟨by omega, Or.inl h8⟩⟩,
          hE := by omega, hbig := hb3, hk := hk, hk2 := hk2, hs := hs, hban := List.not_mem_nil,
          heq := heq }

end A224Leaf

open A224Leaf in
theorem one_repeated_excluded : OneRepeated := by
  intro p q r e f g k hp hq hr hp3 hpq hqr hp8 he hf hg hrep hone hk hk2 hs
  dsimp only
  intro h
  rw [cc_eq p e, cc_eq q f, cc_eq r g, C_eq p e, C_eq q f, C_eq r g] at h
  rw [show (p+1)*cnt p e*((q+1)*cnt q f)*((r+1)*cnt r g) =
      ((p+1)*(q+1)*(r+1))*(cnt p e*cnt q f*cnt r g) by ring,
    show 8*(p+1)*(q+1)*(r+1) = 8*((p+1)*(q+1)*(r+1)) by ring] at h
  have heq := cancelEq _ _ _ k (by positivity) h
  rcases hone with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hN : NN 0 e p q r = p^e*q^1*r^1 := by simp [NN, ex]
    have hL : LL 0 e p q r = cnt p e*cnt q 1*cnt r 1 := by simp [LL, ex]
    exact finish (E := e) checked0 0 rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by decide) hp hq hr hp3 hpq hqr hp8
      (by omega) hk hk2 hs (by rw [hN, hL]; exact heq)
  · have hN : NN 1 f p q r = p^1*q^f*r^1 := by simp [NN, ex]
    have hL : LL 1 f p q r = cnt p 1*cnt q f*cnt r 1 := by simp [LL, ex]
    exact finish (E := f) checked1 1 rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by decide) hp hq hr hp3 hpq hqr hp8
      (by omega) hk hk2 hs (by rw [hN, hL]; exact heq)
  · have hN : NN 2 g p q r = p^1*q^1*r^g := by simp [NN, ex]
    have hL : LL 2 g p q r = cnt p 1*cnt q 1*cnt r g := by simp [LL, ex]
    exact finish (E := g) checked2 2 rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by decide) hp hq hr hp3 hpq hqr hp8
      (by omega) hk hk2 hs (by rw [hN, hL]; exact heq)


#print axioms one_repeated_excluded
end Ordowski224.R3ExtOne
