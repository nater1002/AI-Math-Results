import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack62 : Packet := ⟨63,8,[(8,1), (55,7), (63,8), (937,119)],[(2,1), (370,47)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed62v0 : AllGood 62 63 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed62v1 : AllGood 62 63 8 (370,47) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done62 : IsSquare 62 ∨ NoPoint 62 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack62 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (370,47)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed62v0
  · exact seed62v1)


private def pack63 : Packet := ⟨8,1,[(8,1), (119,15)],[(2,1), (47,6)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed63v0 : AllGood 63 8 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=44) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed63v1 : AllGood 63 8 1 (47,6) := by
  apply block_cover (width:=48) (blocks:=44) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done63 : IsSquare 63 ∨ NoPoint 63 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack63 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (47,6)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed63v0
  · exact seed63v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done64 : IsSquare 64 ∨ NoPoint 64 := Or.inl ⟨8,by decide⟩


private def pack65 : Packet := ⟨129,16,[(129,16), (2072,257)],[(2,1), (782,97)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed65v0 : AllGood 65 129 16 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed65v1 : AllGood 65 129 16 (782,97) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done65 : IsSquare 65 ∨ NoPoint 65 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack65 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (782,97)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed65v0
  · exact seed65v1)


private def pack66 : Packet := ⟨65,8,[(65,8), (1048,129)],[(2,1), (398,49)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed66v0 : AllGood 66 65 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed66v1 : AllGood 66 65 8 (398,49) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done66 : IsSquare 66 ∨ NoPoint 66 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack66 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (398,49)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed66v0
  · exact seed66v1)


private def pack67 : Packet := ⟨48842,5967,[(41,5), (90,11), (131,16), (221,27), (1678,205), (1899,232), (3577,437), (9053,1106), (48842,5967), (790525,96578)],[(2,1), (65,8), (270,33), (5697,696), (23582,2881), (302105,36908)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v0 : AllGood 67 48842 5967 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v1 : AllGood 67 48842 5967 (65,8) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v2 : AllGood 67 48842 5967 (270,33) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v3 : AllGood 67 48842 5967 (5697,696) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v4 : AllGood 67 48842 5967 (23582,2881) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v5 : AllGood 67 48842 5967 (302105,36908) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done67 : IsSquare 67 ∨ NoPoint 67 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack67 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (65,8), (270,33), (5697,696), (23582,2881), (302105,36908)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed67v0
  · exact seed67v1
  · exact seed67v2
  · exact seed67v3
  · exact seed67v4
  · exact seed67v5)


private def pack68 : Packet := ⟨33,4,[(33,4), (536,65)],[(2,1), (32,4), (206,25)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed68v0 : AllGood 68 33 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed68v1 : AllGood 68 33 4 (32,4) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed68v2 : AllGood 68 33 4 (206,25) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done68 : IsSquare 68 ∨ NoPoint 68 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack68 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (32,4), (206,25)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed68v0
  · exact seed68v1
  · exact seed68v2)


private def pack69 : Packet := ⟨7775,936,[(25,3), (83,10), (108,13), (515,62), (623,75), (2384,287), (7775,936), (126784,15263)],[(2,1), (274,33), (922,111), (49034,5903)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v0 : AllGood 69 7775 936 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v1 : AllGood 69 7775 936 (274,33) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v2 : AllGood 69 7775 936 (922,111) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v3 : AllGood 69 7775 936 (49034,5903) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done69 : IsSquare 69 ∨ NoPoint 69 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack69 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (274,33), (922,111), (49034,5903)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed69v0
  · exact seed69v1
  · exact seed69v2
  · exact seed69v3)


private def pack70 : Packet := ⟨251,30,[(17,2), (25,3), (67,8), (92,11), (251,30), (4108,491)],[(2,1), (58,7), (142,17), (1598,191)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v0 : AllGood 70 251 30 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v1 : AllGood 70 251 30 (58,7) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v2 : AllGood 70 251 30 (142,17) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v3 : AllGood 70 251 30 (1598,191) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done70 : IsSquare 70 ∨ NoPoint 70 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack70 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (58,7), (142,17), (1598,191)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed70v0
  · exact seed70v1
  · exact seed70v2
  · exact seed70v3)


private def pack71 : Packet := ⟨3480,413,[(17,2), (42,5), (59,7), (455,54), (514,61), (1483,176), (3480,413), (57163,6784)],[(2,1), (22363,2654)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed71v0 : AllGood 71 3480 413 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed71v1 : AllGood 71 3480 413 (22363,2654) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done71 : IsSquare 71 ∨ NoPoint 71 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack71 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (22363,2654)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed71v0
  · exact seed71v1)


private def pack72 : Packet := ⟨17,2,[(17,2), (280,33)],[(2,1), (110,13)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed72v0 : AllGood 72 17 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed72v1 : AllGood 72 17 2 (110,13) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done72 : IsSquare 72 ∨ NoPoint 72 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack72 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (110,13)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed72v0
  · exact seed72v1)


private def pack73 : Packet := ⟨2281249,267000,[(9,1), (17,2), (94,11), (487,57), (581,68), (1068,125), (17669,2068), (18737,2193), (36406,4261), (200767,23498), (1040241,121751), (1241008,145249), (2281249,267000), (37740992,4417249)],[(2,1), (2042,239), (38542,4511), (14928502,1747249)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v0 : AllGood 73 2281249 267000 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v1 : AllGood 73 2281249 267000 (2042,239) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v2 : AllGood 73 2281249 267000 (38542,4511) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v3 : AllGood 73 2281249 267000 (14928502,1747249) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done73 : IsSquare 73 ∨ NoPoint 73 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack73 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2042,239), (38542,4511), (14928502,1747249)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed73v0
  · exact seed73v1
  · exact seed73v2
  · exact seed73v3)


theorem checked62 (k : ℕ) (lo : 62≤k) (hi : k<74) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done62
  · exact done63
  · exact done64
  · exact done65
  · exact done66
  · exact done67
  · exact done68
  · exact done69
  · exact done70
  · exact done71
  · exact done72
  · exact done73


#print axioms checked62
end Ordowski224.R3Ext.OrdowskiThree
