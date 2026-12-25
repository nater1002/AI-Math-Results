import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack50 : Packet := ⟨99,14,[(99,14), (1393,197)],[(2,1), (502,71)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed50v0 : AllGood 50 99 14 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed50v1 : AllGood 50 99 14 (502,71) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done50 : IsSquare 50 ∨ NoPoint 50 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack50 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (502,71)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed50v0
  · exact seed50v1)


private def pack51 : Packet := ⟨50,7,[(50,7), (707,99)],[(2,1), (257,36)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed51v0 : AllGood 51 50 7 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed51v1 : AllGood 51 50 7 (257,36) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done51 : IsSquare 51 ∨ NoPoint 51 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack51 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (257,36)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed51v0
  · exact seed51v1)


private def pack52 : Packet := ⟨649,90,[(29,4), (36,5), (101,14), (137,19), (649,90), (9223,1279)],[(2,1), (28,4), (50,7), (310,43), (548,76), (3382,469)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v0 : AllGood 52 649 90 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v1 : AllGood 52 649 90 (28,4) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v2 : AllGood 52 649 90 (50,7) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v3 : AllGood 52 649 90 (310,43) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v4 : AllGood 52 649 90 (548,76) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v5 : AllGood 52 649 90 (3382,469) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done52 : IsSquare 52 ∨ NoPoint 52 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack52 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (28,4), (50,7), (310,43), (548,76), (3382,469)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed52v0
  · exact seed52v1
  · exact seed52v2
  · exact seed52v3
  · exact seed52v4
  · exact seed52v5)


private def pack53 : Packet := ⟨66249,9100,[(22,3), (29,4), (51,7), (182,25), (2599,357), (7979,1096), (10578,1453), (18557,2549), (66249,9100), (946043,129949)],[(2,1), (1274,175), (349802,48049)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v0 : AllGood 53 66249 9100 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v1 : AllGood 53 66249 9100 (1274,175) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v2 : AllGood 53 66249 9100 (349802,48049) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done53 : IsSquare 53 ∨ NoPoint 53 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack53 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1274,175), (349802,48049)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed53v0
  · exact seed53v1
  · exact seed53v2)


private def pack54 : Packet := ⟨485,66,[(15,2), (22,3), (147,20), (169,23), (485,66), (6959,947)],[(2,1), (110,15), (2594,353)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed54v0 : AllGood 54 485 66 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed54v1 : AllGood 54 485 66 (110,15) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed54v2 : AllGood 54 485 66 (2594,353) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done54 : IsSquare 54 ∨ NoPoint 54 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack54 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (110,15), (2594,353)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed54v0
  · exact seed54v1
  · exact seed54v2)


private def pack55 : Packet := ⟨89,12,[(15,2), (37,5), (89,12), (1283,173)],[(2,1), (13,2), (163,22), (482,65)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v0 : AllGood 55 89 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v1 : AllGood 55 89 12 (13,2) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v2 : AllGood 55 89 12 (163,22) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v3 : AllGood 55 89 12 (482,65) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done55 : IsSquare 55 ∨ NoPoint 55 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack55 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (13,2), (163,22), (482,65)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed55v0
  · exact seed55v1
  · exact seed55v2
  · exact seed55v3)


private def pack56 : Packet := ⟨15,2,[(15,2), (217,29)],[(2,1), (82,11)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed56v0 : AllGood 56 15 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=36) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed56v1 : AllGood 56 15 2 (82,11) := by
  apply block_cover (width:=48) (blocks:=36) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done56 : IsSquare 56 ∨ NoPoint 56 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack56 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (82,11)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed56v0
  · exact seed56v1)


private def pack57 : Packet := ⟨151,20,[(8,1), (15,2), (68,9), (83,11), (151,20), (2197,291)],[(2,1), (838,111)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed57v0 : AllGood 57 151 20 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed57v1 : AllGood 57 151 20 (838,111) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done57 : IsSquare 57 ∨ NoPoint 57 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack57 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (838,111)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed57v0
  · exact seed57v1)


private def pack58 : Packet := ⟨19603,2574,[(8,1), (15,2), (23,3), (38,5), (61,8), (99,13), (1447,190), (1546,203), (2993,393), (4539,596), (7532,989), (12071,1585), (19603,2574), (286513,37621)],[(2,1), (114,15), (4638,609), (110086,14455)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v0 : AllGood 58 19603 2574 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v1 : AllGood 58 19603 2574 (114,15) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v2 : AllGood 58 19603 2574 (4638,609) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v3 : AllGood 58 19603 2574 (110086,14455) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done58 : IsSquare 58 ∨ NoPoint 58 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack58 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (114,15), (4638,609), (110086,14455)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed58v0
  · exact seed58v1
  · exact seed58v2
  · exact seed58v3)


private def pack59 : Packet := ⟨530,69,[(8,1), (23,3), (169,22), (361,47), (530,69), (7781,1013)],[(2,1), (61,8), (238,31), (3011,392)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v0 : AllGood 59 530 69 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v1 : AllGood 59 530 69 (61,8) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v2 : AllGood 59 530 69 (238,31) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v3 : AllGood 59 530 69 (3011,392) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done59 : IsSquare 59 ∨ NoPoint 59 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack59 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (61,8), (238,31), (3011,392)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed59v0
  · exact seed59v1
  · exact seed59v2
  · exact seed59v3)


private def pack60 : Packet := ⟨31,4,[(8,1), (23,3), (31,4), (457,59)],[(2,1), (22,3), (38,5), (178,23)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v0 : AllGood 60 31 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v1 : AllGood 60 31 4 (22,3) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v2 : AllGood 60 31 4 (38,5) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v3 : AllGood 60 31 4 (178,23) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done60 : IsSquare 60 ∨ NoPoint 60 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack60 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (22,3), (38,5), (178,23)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed60v0
  · exact seed60v1
  · exact seed60v2
  · exact seed60v3)


private def pack61 : Packet := ⟨1766319049,226153980,[(8,1), (39,5), (125,16), (164,21), (453,58), (1070,137), (1523,195), (5639,722), (24079,3083), (29718,3805), (440131,56353), (469849,60158), (2319527,296985), (7428430,951113), (9747957,1248098), (26924344,3447309), (63596645,8142716), (90520989,11590025), (335159612,42912791), (1431159437,183241189), (1766319049,226153980), (26159626123,3349396909)],[(2,1), (242,31), (207966322,26627359), (10262754682,1314011089)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v0 : AllGood 61 1766319049 226153980 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v1 : AllGood 61 1766319049 226153980 (242,31) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v2 : AllGood 61 1766319049 226153980 (207966322,26627359) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v3 : AllGood 61 1766319049 226153980 (10262754682,1314011089) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done61 : IsSquare 61 ∨ NoPoint 61 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack61 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (242,31), (207966322,26627359), (10262754682,1314011089)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed61v0
  · exact seed61v1
  · exact seed61v2
  · exact seed61v3)


theorem checked50 (k : ℕ) (lo : 50≤k) (hi : k<62) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done50
  · exact done51
  · exact done52
  · exact done53
  · exact done54
  · exact done55
  · exact done56
  · exact done57
  · exact done58
  · exact done59
  · exact done60
  · exact done61


#print axioms checked50
end Ordowski224.R3Ext.OrdowskiThree
