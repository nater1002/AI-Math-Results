import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack26 : Packet := ⟨51,10,[(51,10), (515,101)],[(2,1), (158,31)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed26v0 : AllGood 26 51 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed26v1 : AllGood 26 51 10 (158,31) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done26 : IsSquare 26 ∨ NoPoint 26 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack26 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (158,31)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed26v0
  · exact seed26v1)


private def pack27 : Packet := ⟨26,5,[(26,5), (265,51)],[(2,1), (83,16)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed27v0 : AllGood 27 26 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed27v1 : AllGood 27 26 5 (83,16) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done27 : IsSquare 27 ∨ NoPoint 27 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack27 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (83,16)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed27v0
  · exact seed27v1)


private def pack28 : Packet := ⟨127,24,[(16,3), (37,7), (127,24), (1307,247)],[(2,1), (26,5), (58,11), (418,79)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v0 : AllGood 28 127 24 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v1 : AllGood 28 127 24 (26,5) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v2 : AllGood 28 127 24 (58,11) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v3 : AllGood 28 127 24 (418,79) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done28 : IsSquare 28 ∨ NoPoint 28 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack28 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (26,5), (58,11), (418,79)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed28v0
  · exact seed28v1
  · exact seed28v2
  · exact seed28v3)


private def pack29 : Packet := ⟨9801,1820,[(11,2), (16,3), (27,5), (70,13), (727,135), (1524,283), (2251,418), (3775,701), (9801,1820), (101785,18901)],[(2,1), (350,65), (33178,6161)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v0 : AllGood 29 9801 1820 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v1 : AllGood 29 9801 1820 (350,65) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v2 : AllGood 29 9801 1820 (33178,6161) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done29 : IsSquare 29 ∨ NoPoint 29 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack29 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (350,65), (33178,6161)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed29v0
  · exact seed29v1
  · exact seed29v2)


private def pack30 : Packet := ⟨11,2,[(11,2), (115,21)],[(2,1), (38,7)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed30v0 : AllGood 30 11 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed30v1 : AllGood 30 11 2 (38,7) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done30 : IsSquare 30 ∨ NoPoint 30 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack30 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (38,7)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed30v0
  · exact seed30v1)


private def pack31 : Packet := ⟨1520,273,[(6,1), (11,2), (39,7), (206,37), (657,118), (863,155), (1520,273), (16063,2885)],[(2,1), (33,6), (618,111), (5423,974)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v0 : AllGood 31 1520 273 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v1 : AllGood 31 1520 273 (33,6) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v2 : AllGood 31 1520 273 (618,111) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v3 : AllGood 31 1520 273 (5423,974) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done31 : IsSquare 31 ∨ NoPoint 31 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack31 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (33,6), (618,111), (5423,974)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed31v0
  · exact seed31v1
  · exact seed31v2
  · exact seed31v3)


private def pack32 : Packet := ⟨17,3,[(6,1), (11,2), (17,3), (181,32)],[(2,1), (10,2), (22,4), (62,11)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v0 : AllGood 32 17 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v1 : AllGood 32 17 3 (10,2) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v2 : AllGood 32 17 3 (22,4) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v3 : AllGood 32 17 3 (62,11) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done32 : IsSquare 32 ∨ NoPoint 32 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack32 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (10,2), (22,4), (62,11)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed32v0
  · exact seed32v1
  · exact seed32v2
  · exact seed32v3)


private def pack33 : Packet := ⟨23,4,[(6,1), (17,3), (23,4), (247,43)],[(2,1), (86,15)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed33v0 : AllGood 33 23 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed33v1 : AllGood 33 23 4 (86,15) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done33 : IsSquare 33 ∨ NoPoint 33 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack33 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (86,15)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed33v0
  · exact seed33v1)


private def pack34 : Packet := ⟨35,6,[(6,1), (29,5), (35,6), (379,65)],[(2,1), (134,23)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed34v0 : AllGood 34 35 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed34v1 : AllGood 34 35 6 (134,23) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done34 : IsSquare 34 ∨ NoPoint 34 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack34 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (134,23)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed34v0
  · exact seed34v1)


private def pack35 : Packet := ⟨6,1,[(6,1), (65,11)],[(2,1), (23,4)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed35v0 : AllGood 35 6 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=49) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed35v1 : AllGood 35 6 1 (23,4) := by
  apply block_cover (width:=48) (blocks:=49) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done35 : IsSquare 35 ∨ NoPoint 35 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack35 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (23,4)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed35v0
  · exact seed35v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done36 : IsSquare 36 ∨ NoPoint 36 := Or.inl ⟨6,by decide⟩


private def pack37 : Packet := ⟨73,12,[(73,12), (882,145)],[(2,1), (298,49)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed37v0 : AllGood 37 73 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed37v1 : AllGood 37 73 12 (298,49) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done37 : IsSquare 37 ∨ NoPoint 37 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack37 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (298,49)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed37v0
  · exact seed37v1)


theorem checked26 (k : ℕ) (lo : 26≤k) (hi : k<38) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done26
  · exact done27
  · exact done28
  · exact done29
  · exact done30
  · exact done31
  · exact done32
  · exact done33
  · exact done34
  · exact done35
  · exact done36
  · exact done37


#print axioms checked26
end Ordowski224.R3Ext.OrdowskiThree
