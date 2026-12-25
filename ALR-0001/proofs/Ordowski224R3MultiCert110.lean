import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack110 : Packet := ⟨21,2,[(21,2), (430,41)],[(2,1), (178,17)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed110v0 : AllGood 110 21 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=33) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed110v1 : AllGood 110 21 2 (178,17) := by
  apply block_cover (width:=48) (blocks:=33) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done110 : IsSquare 110 ∨ NoPoint 110 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack110 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (178,17)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed110v0
  · exact seed110v1)


private def pack111 : Packet := ⟨295,28,[(11,1), (21,2), (137,13), (158,15), (295,28), (6058,575)],[(2,1), (2518,239)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed111v0 : AllGood 111 295 28 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed111v1 : AllGood 111 295 28 (2518,239) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done111 : IsSquare 111 ∨ NoPoint 111 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack111 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2518,239)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed111v0
  · exact seed111v1)


private def pack112 : Packet := ⟨127,12,[(11,1), (21,2), (53,5), (74,7), (127,12), (2614,247)],[(2,1), (30,3), (222,21), (1090,103)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v0 : AllGood 112 127 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v1 : AllGood 112 127 12 (30,3) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v2 : AllGood 112 127 12 (222,21) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v3 : AllGood 112 127 12 (1090,103) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done112 : IsSquare 112 ∨ NoPoint 112 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack112 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (30,3), (222,21), (1090,103)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed112v0
  · exact seed112v1
  · exact seed112v2
  · exact seed112v3)


private def pack113 : Packet := ⟨1204353,113296,[(11,1), (21,2), (32,3), (85,8), (202,19), (287,27), (489,46), (776,73), (16009,1506), (16785,1579), (32794,3085), (49579,4664), (131952,12413), (313483,29490), (445435,41903), (758918,71393), (1204353,113296), (24845978,2337313)],[(2,1), (10393742,977761)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed113v0 : AllGood 113 1204353 113296 (2,1) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed113v1 : AllGood 113 1204353 113296 (10393742,977761) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done113 : IsSquare 113 ∨ NoPoint 113 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack113 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (10393742,977761)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed113v0
  · exact seed113v1)


private def pack114 : Packet := ⟨1025,96,[(11,1), (32,3), (331,31), (694,65), (1025,96), (21194,1985)],[(2,1), (74,7), (758,71), (8894,833)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v0 : AllGood 114 1025 96 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v1 : AllGood 114 1025 96 (74,7) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v2 : AllGood 114 1025 96 (758,71) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v3 : AllGood 114 1025 96 (8894,833) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done114 : IsSquare 114 ∨ NoPoint 114 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack114 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (74,7), (758,71), (8894,833)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed114v0
  · exact seed114v1
  · exact seed114v2
  · exact seed114v3)


private def pack115 : Packet := ⟨1126,105,[(11,1), (32,3), (43,4), (75,7), (118,11), (193,18), (311,29), (815,76), (1126,105), (23335,2176)],[(2,1), (182,17), (343,32), (9823,916)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v0 : AllGood 115 1126 105 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v1 : AllGood 115 1126 105 (182,17) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v2 : AllGood 115 1126 105 (343,32) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v3 : AllGood 115 1126 105 (9823,916) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done115 : IsSquare 115 ∨ NoPoint 115 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack115 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (182,17), (343,32), (9823,916)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed115v0
  · exact seed115v1
  · exact seed115v2
  · exact seed115v3)


private def pack116 : Packet := ⟨9801,910,[(11,1), (43,4), (97,9), (140,13), (657,61), (797,74), (2251,209), (7550,701), (9801,910), (203570,18901)],[(2,1), (118,11), (172,16), (3188,296), (4642,431), (85958,7981)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v0 : AllGood 116 9801 910 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v1 : AllGood 116 9801 910 (118,11) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v2 : AllGood 116 9801 910 (172,16) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v3 : AllGood 116 9801 910 (3188,296) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v4 : AllGood 116 9801 910 (4642,431) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v5 : AllGood 116 9801 910 (85958,7981) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done116 : IsSquare 116 ∨ NoPoint 116 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack116 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (118,11), (172,16), (3188,296), (4642,431), (85958,7981)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed116v0
  · exact seed116v1
  · exact seed116v2
  · exact seed116v3
  · exact seed116v4
  · exact seed116v5)


private def pack117 : Packet := ⟨649,60,[(11,1), (54,5), (119,11), (530,49), (649,60), (13510,1249)],[(2,1), (5722,529)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed117v0 : AllGood 117 649 60 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed117v1 : AllGood 117 649 60 (5722,529) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done117 : IsSquare 117 ∨ NoPoint 117 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack117 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (5722,529)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed117v0
  · exact seed117v1)


private def pack118 : Packet := ⟨306917,28254,[(11,1), (76,7), (239,22), (554,51), (5779,532), (12112,1115), (42115,3877), (264802,24377), (306917,28254), (6403142,589457)],[(2,1), (706,65), (24778,2281), (2720138,250409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v0 : AllGood 118 306917 28254 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v1 : AllGood 118 306917 28254 (706,65) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v2 : AllGood 118 306917 28254 (24778,2281) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v3 : AllGood 118 306917 28254 (2720138,250409) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done118 : IsSquare 118 ∨ NoPoint 118 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack118 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (706,65), (24778,2281), (2720138,250409)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed118v0
  · exact seed118v1
  · exact seed118v2
  · exact seed118v3)


private def pack119 : Packet := ⟨120,11,[(11,1), (109,10), (120,11), (2509,230)],[(2,1), (19,2), (338,31), (1069,98)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v0 : AllGood 119 120 11 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v1 : AllGood 119 120 11 (19,2) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v2 : AllGood 119 120 11 (338,31) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v3 : AllGood 119 120 11 (1069,98) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done119 : IsSquare 119 ∨ NoPoint 119 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack119 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (19,2), (338,31), (1069,98)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed119v0
  · exact seed119v1
  · exact seed119v2
  · exact seed119v3)


private def pack120 : Packet := ⟨11,1,[(11,1), (230,21)],[(2,1), (98,9)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed120v0 : AllGood 120 11 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed120v1 : AllGood 120 11 1 (98,9) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done120 : IsSquare 120 ∨ NoPoint 120 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack120 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (98,9)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed120v0
  · exact seed120v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done121 : IsSquare 121 ∨ NoPoint 121 := Or.inl ⟨11,by decide⟩


theorem checked110 (k : ℕ) (lo : 110≤k) (hi : k<122) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done110
  · exact done111
  · exact done112
  · exact done113
  · exact done114
  · exact done115
  · exact done116
  · exact done117
  · exact done118
  · exact done119
  · exact done120
  · exact done121


#print axioms checked110
end Ordowski224.R3Ext.OrdowskiThree
