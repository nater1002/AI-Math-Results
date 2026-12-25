import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack74 : Packet := ⟨3699,430,[(9,1), (17,2), (26,3), (43,5), (714,83), (757,88), (1471,171), (2228,259), (3699,430), (61412,7139)],[(2,1), (146,17), (886,103), (24422,2839)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v0 : AllGood 74 3699 430 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v1 : AllGood 74 3699 430 (146,17) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v2 : AllGood 74 3699 430 (886,103) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v3 : AllGood 74 3699 430 (24422,2839) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done74 : IsSquare 74 ∨ NoPoint 74 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack74 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (146,17), (886,103), (24422,2839)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed74v0
  · exact seed74v1
  · exact seed74v2
  · exact seed74v3)


private def pack75 : Packet := ⟨26,3,[(9,1), (17,2), (26,3), (433,50)],[(2,1), (173,20)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed75v0 : AllGood 75 26 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed75v1 : AllGood 75 26 3 (173,20) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done75 : IsSquare 75 ∨ NoPoint 75 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack75 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (173,20)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed75v0
  · exact seed75v1)


private def pack76 : Packet := ⟨57799,6630,[(9,1), (26,3), (35,4), (61,7), (340,39), (1421,163), (7445,854), (8866,1017), (16311,1871), (41488,4759), (57799,6630), (966272,110839)],[(2,1), (78,9), (1142,131), (1822,209), (26598,3051), (388282,44539)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v0 : AllGood 76 57799 6630 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v1 : AllGood 76 57799 6630 (78,9) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v2 : AllGood 76 57799 6630 (1142,131) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v3 : AllGood 76 57799 6630 (1822,209) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v4 : AllGood 76 57799 6630 (26598,3051) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v5 : AllGood 76 57799 6630 (388282,44539) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done76 : IsSquare 76 ∨ NoPoint 76 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack76 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (78,9), (1142,131), (1822,209), (26598,3051), (388282,44539)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed76v0
  · exact seed76v1
  · exact seed76v2
  · exact seed76v3
  · exact seed76v4
  · exact seed76v5)


private def pack77 : Packet := ⟨351,40,[(9,1), (35,4), (79,9), (272,31), (351,40), (5888,671)],[(2,1), (2378,271)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed77v0 : AllGood 77 351 40 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed77v1 : AllGood 77 351 40 (2378,271) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done77 : IsSquare 77 ∨ NoPoint 77 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack77 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2378,271)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed77v0
  · exact seed77v1)


private def pack78 : Packet := ⟨53,6,[(9,1), (44,5), (53,6), (892,101)],[(2,1), (362,41)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed78v0 : AllGood 78 53 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed78v1 : AllGood 78 53 6 (362,41) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done78 : IsSquare 78 ∨ NoPoint 78 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack78 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (362,41)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed78v0
  · exact seed78v1)


private def pack79 : Packet := ⟨80,9,[(9,1), (71,8), (80,9), (1351,152)],[(2,1), (551,62)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed79v0 : AllGood 79 80 9 (2,1) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed79v1 : AllGood 79 80 9 (551,62) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done79 : IsSquare 79 ∨ NoPoint 79 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack79 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (551,62)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed79v0
  · exact seed79v1)


private def pack80 : Packet := ⟨9,1,[(9,1), (152,17)],[(2,1), (62,7)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed80v0 : AllGood 80 9 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=42) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed80v1 : AllGood 80 9 1 (62,7) := by
  apply block_cover (width:=48) (blocks:=42) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done80 : IsSquare 80 ∨ NoPoint 80 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack80 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (62,7)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed80v0
  · exact seed80v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done81 : IsSquare 81 ∨ NoPoint 81 := Or.inl ⟨9,by decide⟩


private def pack82 : Packet := ⟨163,18,[(163,18), (2943,325)],[(2,1), (1150,127)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed82v0 : AllGood 82 163 18 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed82v1 : AllGood 82 163 18 (1150,127) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done82 : IsSquare 82 ∨ NoPoint 82 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack82 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1150,127)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed82v0
  · exact seed82v1)


private def pack83 : Packet := ⟨82,9,[(82,9), (1485,163)],[(2,1), (583,64)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed83v0 : AllGood 83 82 9 (2,1) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed83v1 : AllGood 83 82 9 (583,64) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done83 : IsSquare 83 ∨ NoPoint 83 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack83 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (583,64)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed83v0
  · exact seed83v1)


private def pack84 : Packet := ⟨55,6,[(55,6), (999,109)],[(2,1), (16,2), (26,3), (82,9), (128,14), (394,43)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v0 : AllGood 84 55 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v1 : AllGood 84 55 6 (16,2) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v2 : AllGood 84 55 6 (26,3) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v3 : AllGood 84 55 6 (82,9) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v4 : AllGood 84 55 6 (128,14) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v5 : AllGood 84 55 6 (394,43) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done84 : IsSquare 84 ∨ NoPoint 84 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack84 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (16,2), (26,3), (82,9), (128,14), (394,43)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed84v0
  · exact seed84v1
  · exact seed84v2
  · exact seed84v3
  · exact seed84v4
  · exact seed84v5)


private def pack85 : Packet := ⟨285769,30996,[(37,4), (46,5), (83,9), (378,41), (6887,747), (27926,3029), (34813,3776), (62739,6805), (285769,30996), (5206581,564733)],[(2,1), (138,15), (3402,369), (83778,9087), (2063122,223777)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v0 : AllGood 85 285769 30996 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v1 : AllGood 85 285769 30996 (138,15) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v2 : AllGood 85 285769 30996 (3402,369) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v3 : AllGood 85 285769 30996 (83778,9087) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v4 : AllGood 85 285769 30996 (2063122,223777) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done85 : IsSquare 85 ∨ NoPoint 85 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack85 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (138,15), (3402,369), (83778,9087), (2063122,223777)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact seed85v0
  · exact seed85v1
  · exact seed85v2
  · exact seed85v3
  · exact seed85v4)


theorem checked74 (k : ℕ) (lo : 74≤k) (hi : k<86) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done74
  · exact done75
  · exact done76
  · exact done77
  · exact done78
  · exact done79
  · exact done80
  · exact done81
  · exact done82
  · exact done83
  · exact done84
  · exact done85


#print axioms checked74
end Ordowski224.R3Ext.OrdowskiThree
