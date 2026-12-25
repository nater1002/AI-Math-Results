import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack53 : Packet := ⟨66249,9100,[(22,3), (29,4), (51,7), (182,25), (2599,357), (7979,1096), (10578,1453), (18557,2549), (66249,9100), (946043,129949)],[(2,1), (1274,175), (349802,48049)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v0 : AllGood 53 66249 9100 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v1 : AllGood 53 66249 9100 (1274,175) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v2 : AllGood 53 66249 9100 (349802,48049) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed54v1 : AllGood 54 485 66 (110,15) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed54v2 : AllGood 54 485 66 (2594,353) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v1 : AllGood 55 89 12 (13,2) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v2 : AllGood 55 89 12 (163,22) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v3 : AllGood 55 89 12 (482,65) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed56v1 : AllGood 56 15 2 (82,11) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed57v1 : AllGood 57 151 20 (838,111) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v1 : AllGood 58 19603 2574 (114,15) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v2 : AllGood 58 19603 2574 (4638,609) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v3 : AllGood 58 19603 2574 (110086,14455) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v1 : AllGood 59 530 69 (61,8) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v2 : AllGood 59 530 69 (238,31) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v3 : AllGood 59 530 69 (3011,392) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v1 : AllGood 60 31 4 (22,3) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v2 : AllGood 60 31 4 (38,5) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v3 : AllGood 60 31 4 (178,23) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v1 : AllGood 61 1766319049 226153980 (242,31) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v2 : AllGood 61 1766319049 226153980 (207966322,26627359) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v3 : AllGood 61 1766319049 226153980 (10262754682,1314011089) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack62 : Packet := ⟨63,8,[(8,1), (55,7), (63,8), (937,119)],[(2,1), (370,47)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed62v0 : AllGood 62 63 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed62v1 : AllGood 62 63 8 (370,47) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed63v1 : AllGood 63 8 1 (47,6) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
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


theorem checked53 (k : ℕ) (lo : 53≤k) (hi : k<65) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done53
  · exact done54
  · exact done55
  · exact done56
  · exact done57
  · exact done58
  · exact done59
  · exact done60
  · exact done61
  · exact done62
  · exact done63
  · exact done64

#print axioms checked53

end OrdowskiExternalMid.OrdowskiMixed
