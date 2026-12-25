import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack125 : Packet := ⟨930249,83204,[(56,5), (67,6), (123,11), (682,61), (15127,1353), (76317,6826), (91444,8179), (167761,15005), (930249,83204), (20633239,1845493)],[(2,1), (7502,671), (8540002,763841)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed125v0 : AllGood 125 930249 83204 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed125v1 : AllGood 125 930249 83204 (7502,671) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed125v2 : AllGood 125 930249 83204 (8540002,763841) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done125 : IsSquare 125 ∨ NoPoint 125 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack125 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (7502,671), (8540002,763841)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed125v0
  · exact seed125v1
  · exact seed125v2)


private def pack126 : Packet := ⟨449,40,[(45,4), (101,9), (449,40), (9979,889)],[(2,1), (4142,369)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed126v0 : AllGood 126 449 40 (2,1) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed126v1 : AllGood 126 449 40 (4142,369) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done126 : IsSquare 126 ∨ NoPoint 126 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack126 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (4142,369)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed126v0
  · exact seed126v1)


private def pack127 : Packet := ⟨4730624,419775,[(34,3), (45,4), (124,11), (293,26), (2175,193), (24218,2149), (171701,15236), (367620,32621), (906941,80478), (1274561,113099), (4730624,419775), (105348289,9348149)],[(2,1), (383,34), (759458,67391), (43850177,3891074)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v0 : AllGood 127 4730624 419775 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v1 : AllGood 127 4730624 419775 (383,34) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v2 : AllGood 127 4730624 419775 (759458,67391) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v3 : AllGood 127 4730624 419775 (43850177,3891074) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done127 : IsSquare 127 ∨ NoPoint 127 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack127 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (383,34), (759458,67391), (43850177,3891074)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed127v0
  · exact seed127v1
  · exact seed127v2
  · exact seed127v3)


private def pack128 : Packet := ⟨577,51,[(34,3), (181,16), (577,51), (12875,1138)],[(2,1), (158,14), (226,20), (5374,475)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v0 : AllGood 128 577 51 (2,1) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v1 : AllGood 128 577 51 (158,14) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v2 : AllGood 128 577 51 (226,20) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v3 : AllGood 128 577 51 (5374,475) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done128 : IsSquare 128 ∨ NoPoint 128 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack128 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (158,14), (226,20), (5374,475)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed128v0
  · exact seed128v1
  · exact seed128v2
  · exact seed128v3)


private def pack129 : Packet := ⟨16855,1484,[(23,2), (34,3), (125,11), (159,14), (1079,95), (1238,109), (4793,422), (6031,531), (16855,1484), (376841,33179)],[(2,1), (170,15), (6190,545), (157726,13887)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v0 : AllGood 129 16855 1484 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v1 : AllGood 129 16855 1484 (170,15) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v2 : AllGood 129 16855 1484 (6190,545) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v3 : AllGood 129 16855 1484 (157726,13887) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done129 : IsSquare 129 ∨ NoPoint 129 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack129 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (170,15), (6190,545), (157726,13887)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed129v0
  · exact seed129v1
  · exact seed129v2
  · exact seed129v3)


private def pack130 : Packet := ⟨6499,570,[(23,2), (57,5), (1277,112), (2611,229), (6499,570), (145589,12769)],[(2,1), (102,9), (262,23), (1562,137), (4002,351), (61102,5359)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v0 : AllGood 130 6499 570 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v1 : AllGood 130 6499 570 (102,9) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v2 : AllGood 130 6499 570 (262,23) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v3 : AllGood 130 6499 570 (1562,137) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v4 : AllGood 130 6499 570 (4002,351) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v5 : AllGood 130 6499 570 (61102,5359) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done130 : IsSquare 130 ∨ NoPoint 130 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack130 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (102,9), (262,23), (1562,137), (4002,351), (61102,5359)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed130v0
  · exact seed130v1
  · exact seed130v2
  · exact seed130v3
  · exact seed130v4
  · exact seed130v5)


private def pack131 : Packet := ⟨10610,927,[(23,2), (103,9), (1156,101), (4727,413), (10610,927), (238147,20807)],[(2,1), (100217,8756)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed131v0 : AllGood 131 10610 927 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed131v1 : AllGood 131 10610 927 (100217,8756) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done131 : IsSquare 131 ∨ NoPoint 131 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack131 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (100217,8756)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed131v0
  · exact seed131v1)


private def pack132 : Packet := ⟨23,2,[(23,2), (517,45)],[(2,1), (20,2), (68,6), (218,19)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v0 : AllGood 132 23 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v1 : AllGood 132 23 2 (20,2) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v2 : AllGood 132 23 2 (68,6) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v3 : AllGood 132 23 2 (218,19) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done132 : IsSquare 132 ∨ NoPoint 132 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack132 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (20,2), (68,6), (218,19)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed132v0
  · exact seed132v1
  · exact seed132v2
  · exact seed132v3)


private def pack133 : Packet := ⟨2588599,224460,[(12,1), (23,2), (173,15), (888,77), (1061,92), (1949,169), (3010,261), (7969,691), (10979,952), (18948,1643), (29927,2595), (168583,14618), (1210008,104921), (1378591,119539), (2588599,224460), (58327769,5057659)],[(2,1), (4786,415), (34886,3025), (24675982,2139679)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v0 : AllGood 133 2588599 224460 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v1 : AllGood 133 2588599 224460 (4786,415) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v2 : AllGood 133 2588599 224460 (34886,3025) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v3 : AllGood 133 2588599 224460 (24675982,2139679) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done133 : IsSquare 133 ∨ NoPoint 133 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack133 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (4786,415), (34886,3025), (24675982,2139679)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed133v0
  · exact seed133v1
  · exact seed133v2
  · exact seed133v3)


private def pack134 : Packet := ⟨145925,12606,[(12,1), (23,2), (58,5), (81,7), (301,26), (382,33), (4121,356), (4503,389), (17630,1523), (22133,1912), (61896,5347), (84029,7259), (145925,12606), (3294379,284591)],[(2,1), (266,23), (35642,3079), (1397354,120713)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v0 : AllGood 134 145925 12606 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v1 : AllGood 134 145925 12606 (266,23) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v2 : AllGood 134 145925 12606 (35642,3079) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v3 : AllGood 134 145925 12606 (1397354,120713) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed135v1 : AllGood 135 244 21 (2347,202) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed136v1 : AllGood 136 35 3 (338,29) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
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


theorem checked125 (k : ℕ) (lo : 125≤k) (hi : k<137) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done125
  · exact done126
  · exact done127
  · exact done128
  · exact done129
  · exact done130
  · exact done131
  · exact done132
  · exact done133
  · exact done134
  · exact done135
  · exact done136

#print axioms checked125

end OrdowskiExternalMid.OrdowskiMixed
