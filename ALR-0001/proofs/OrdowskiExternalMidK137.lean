import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack137 : Packet := ⟨6083073,519712,[(12,1), (35,3), (82,7), (117,10), (199,17), (515,44), (1229,105), (1744,149), (39597,3383), (41341,3532), (122279,10447), (285899,24426), (408178,34873), (694077,59299), (1796332,153471), (4286741,366241), (6083073,519712), (138114347,11799905)],[(2,1), (550,47), (735418,62831), (59034398,5043649)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v0 : AllGood 137 6083073 519712 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v1 : AllGood 137 6083073 519712 (550,47) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v2 : AllGood 137 6083073 519712 (735418,62831) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v3 : AllGood 137 6083073 519712 (59034398,5043649) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed138v1 : AllGood 138 47 4 (458,39) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v1 : AllGood 139 77563250 6578829 (141,12) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v2 : AllGood 139 77563250 6578829 (554,47) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v3 : AllGood 139 77563250 6578829 (15987,1356) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v4 : AllGood 139 77563250 6578829 (327486,27777) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v5 : AllGood 139 77563250 6578829 (9449357,801484) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v6 : AllGood 139 77563250 6578829 (37068522,3144111) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v7 : AllGood 139 77563250 6578829 (759330731,64405592) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v1 : AllGood 140 71 6 (58,5) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v2 : AllGood 140 71 6 (82,7) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v3 : AllGood 140 71 6 (698,59) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed141v1 : AllGood 141 95 8 (938,79) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed142v1 : AllGood 142 143 12 (1418,119) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed143v1 : AllGood 143 12 1 (119,10) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed145v1 : AllGood 145 289 24 (2902,241) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack146 : Packet := ⟨145,12,[(145,12), (3492,289)],[(2,1), (1462,121)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed146v0 : AllGood 146 145 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed146v1 : AllGood 146 145 12 (1462,121) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done146 : IsSquare 146 ∨ NoPoint 146 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack146 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1462,121)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed146v0
  · exact seed146v1)


private def pack147 : Packet := ⟨97,8,[(97,8), (2340,193)],[(2,1), (47,4), (145,12), (982,81)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v0 : AllGood 147 97 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v1 : AllGood 147 97 8 (47,4) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v2 : AllGood 147 97 8 (145,12) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v3 : AllGood 147 97 8 (982,81) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done147 : IsSquare 147 ∨ NoPoint 147 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack147 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (47,4), (145,12), (982,81)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed147v0
  · exact seed147v1
  · exact seed147v2
  · exact seed147v3)


private def pack148 : Packet := ⟨73,6,[(73,6), (1764,145)],[(2,1), (72,6), (742,61)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v0 : AllGood 148 73 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v1 : AllGood 148 73 6 (72,6) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v2 : AllGood 148 73 6 (742,61) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done148 : IsSquare 148 ∨ NoPoint 148 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack148 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (72,6), (742,61)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed148v0
  · exact seed148v1
  · exact seed148v2)


theorem checked137 (k : ℕ) (lo : 137≤k) (hi : k<149) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done137
  · exact done138
  · exact done139
  · exact done140
  · exact done141
  · exact done142
  · exact done143
  · exact done144
  · exact done145
  · exact done146
  · exact done147
  · exact done148

#print axioms checked137

end OrdowskiExternalMid.OrdowskiMixed
