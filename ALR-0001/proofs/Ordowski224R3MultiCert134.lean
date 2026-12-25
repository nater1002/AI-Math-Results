import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack134 : Packet := ⟨145925,12606,[(12,1), (23,2), (58,5), (81,7), (301,26), (382,33), (4121,356), (4503,389), (17630,1523), (22133,1912), (61896,5347), (84029,7259), (145925,12606), (3294379,284591)],[(2,1), (266,23), (35642,3079), (1397354,120713)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v0 : AllGood 134 145925 12606 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v1 : AllGood 134 145925 12606 (266,23) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v2 : AllGood 134 145925 12606 (35642,3079) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v3 : AllGood 134 145925 12606 (1397354,120713) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done134 : IsSquare 134 ∨ NoPoint 134 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack134 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (266,23), (35642,3079), (1397354,120713)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed134v0
  · exact seed134v1
  · exact seed134v2
  · exact seed134v3)


private def pack135 : Packet := ⟨244,21,[(12,1), (23,2), (35,3), (58,5), (93,8), (151,13), (244,21), (5519,475)],[(2,1), (2347,202)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed135v0 : AllGood 135 244 21 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed135v1 : AllGood 135 244 21 (2347,202) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done135 : IsSquare 135 ∨ NoPoint 135 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack135 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2347,202)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed135v0
  · exact seed135v1)


private def pack136 : Packet := ⟨35,3,[(12,1), (23,2), (35,3), (793,68)],[(2,1), (338,29)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed136v0 : AllGood 136 35 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed136v1 : AllGood 136 35 3 (338,29) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done136 : IsSquare 136 ∨ NoPoint 136 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack136 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (338,29)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed136v0
  · exact seed136v1)


private def pack137 : Packet := ⟨6083073,519712,[(12,1), (35,3), (82,7), (117,10), (199,17), (515,44), (1229,105), (1744,149), (39597,3383), (41341,3532), (122279,10447), (285899,24426), (408178,34873), (694077,59299), (1796332,153471), (4286741,366241), (6083073,519712), (138114347,11799905)],[(2,1), (550,47), (735418,62831), (59034398,5043649)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v0 : AllGood 137 6083073 519712 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v1 : AllGood 137 6083073 519712 (550,47) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v2 : AllGood 137 6083073 519712 (735418,62831) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v3 : AllGood 137 6083073 519712 (59034398,5043649) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done137 : IsSquare 137 ∨ NoPoint 137 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack137 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (550,47), (735418,62831), (59034398,5043649)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed137v0
  · exact seed137v1
  · exact seed137v2
  · exact seed137v3)


private def pack138 : Packet := ⟨47,4,[(12,1), (35,3), (47,4), (1069,91)],[(2,1), (458,39)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed138v0 : AllGood 138 47 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed138v1 : AllGood 138 47 4 (458,39) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done138 : IsSquare 138 ∨ NoPoint 138 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack138 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (458,39)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed138v0
  · exact seed138v1)


private def pack139 : Packet := ⟨77563250,6578829,[(12,1), (47,4), (59,5), (224,19), (1627,138), (1851,157), (3478,295), (8807,747), (100355,8512), (209517,17771), (309872,26283), (519389,44054), (3945595,334661), (12356174,1048037), (16301769,1382698), (61261481,5196131), (77563250,6578829), (1767652981,149930369)],[(2,1), (141,12), (554,47), (15987,1356), (327486,27777), (9449357,801484), (37068522,3144111), (759330731,64405592)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v0 : AllGood 139 77563250 6578829 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v1 : AllGood 139 77563250 6578829 (141,12) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v2 : AllGood 139 77563250 6578829 (554,47) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v3 : AllGood 139 77563250 6578829 (15987,1356) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v4 : AllGood 139 77563250 6578829 (327486,27777) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v5 : AllGood 139 77563250 6578829 (9449357,801484) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v6 : AllGood 139 77563250 6578829 (37068522,3144111) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v7 : AllGood 139 77563250 6578829 (759330731,64405592) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done139 : IsSquare 139 ∨ NoPoint 139 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack139 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (141,12), (554,47), (15987,1356), (327486,27777), (9449357,801484), (37068522,3144111), (759330731,64405592)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed139v0
  · exact seed139v1
  · exact seed139v2
  · exact seed139v3
  · exact seed139v4
  · exact seed139v5
  · exact seed139v6
  · exact seed139v7)


private def pack140 : Packet := ⟨71,6,[(12,1), (59,5), (71,6), (1621,137)],[(2,1), (58,5), (82,7), (698,59)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v0 : AllGood 140 71 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v1 : AllGood 140 71 6 (58,5) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v2 : AllGood 140 71 6 (82,7) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v3 : AllGood 140 71 6 (698,59) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done140 : IsSquare 140 ∨ NoPoint 140 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack140 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (58,5), (82,7), (698,59)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed140v0
  · exact seed140v1
  · exact seed140v2
  · exact seed140v3)


private def pack141 : Packet := ⟨95,8,[(12,1), (83,7), (95,8), (2173,183)],[(2,1), (938,79)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed141v0 : AllGood 141 95 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed141v1 : AllGood 141 95 8 (938,79) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done141 : IsSquare 141 ∨ NoPoint 141 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack141 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (938,79)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed141v0
  · exact seed141v1)


private def pack142 : Packet := ⟨143,12,[(12,1), (131,11), (143,12), (3277,275)],[(2,1), (1418,119)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed142v0 : AllGood 142 143 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed142v1 : AllGood 142 143 12 (1418,119) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done142 : IsSquare 142 ∨ NoPoint 142 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack142 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1418,119)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed142v0
  · exact seed142v1)


private def pack143 : Packet := ⟨12,1,[(12,1), (275,23)],[(2,1), (119,10)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed143v0 : AllGood 143 12 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=39) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed143v1 : AllGood 143 12 1 (119,10) := by
  apply block_cover (width:=48) (blocks:=39) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done143 : IsSquare 143 ∨ NoPoint 143 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack143 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (119,10)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed143v0
  · exact seed143v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done144 : IsSquare 144 ∨ NoPoint 144 := Or.inl ⟨12,by decide⟩


private def pack145 : Packet := ⟨289,24,[(289,24), (6948,577)],[(2,1), (2902,241)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed145v0 : AllGood 145 289 24 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed145v1 : AllGood 145 289 24 (2902,241) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done145 : IsSquare 145 ∨ NoPoint 145 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack145 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2902,241)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed145v0
  · exact seed145v1)


theorem checked134 (k : ℕ) (lo : 134≤k) (hi : k<146) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done134
  · exact done135
  · exact done136
  · exact done137
  · exact done138
  · exact done139
  · exact done140
  · exact done141
  · exact done142
  · exact done143
  · exact done144
  · exact done145


#print axioms checked134
end Ordowski224.R3Ext.OrdowskiThree
