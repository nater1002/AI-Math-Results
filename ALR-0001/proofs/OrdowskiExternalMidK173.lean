import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack173 : Packet := ⟨2499849,190060,[(79,6), (92,7), (171,13), (1118,85), (29239,2223), (176552,13423), (205791,15646), (382343,29069), (2499849,190060), (65378417,4970629)],[(2,1), (14534,1105), (27880682,2119729)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed173v0 : AllGood 173 2499849 190060 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed173v1 : AllGood 173 2499849 190060 (14534,1105) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed173v2 : AllGood 173 2499849 190060 (27880682,2119729) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done173 : IsSquare 173 ∨ NoPoint 173 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack173 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (14534,1105), (27880682,2119729)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed173v0
  · exact seed173v1
  · exact seed173v2)


private def pack174 : Packet := ⟨1451,110,[(66,5), (277,21), (1451,110), (38003,2881)],[(2,1), (118,9), (1042,79), (16238,1231)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v0 : AllGood 174 1451 110 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v1 : AllGood 174 1451 110 (118,9) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v2 : AllGood 174 1451 110 (1042,79) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v3 : AllGood 174 1451 110 (16238,1231) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done174 : IsSquare 174 ∨ NoPoint 174 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack174 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (118,9), (1042,79), (16238,1231)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed174v0
  · exact seed174v1
  · exact seed174v2
  · exact seed174v3)


private def pack175 : Packet := ⟨2024,153,[(53,4), (119,9), (172,13), (463,35), (2024,153), (53087,4013)],[(2,1), (23,2), (198,15), (873,66), (6998,529), (22727,1718)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v0 : AllGood 175 2024 153 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v1 : AllGood 175 2024 153 (23,2) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v2 : AllGood 175 2024 153 (198,15) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v3 : AllGood 175 2024 153 (873,66) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v4 : AllGood 175 2024 153 (6998,529) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v5 : AllGood 175 2024 153 (22727,1718) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done175 : IsSquare 175 ∨ NoPoint 175 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack175 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (23,2), (198,15), (873,66), (6998,529), (22727,1718)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed175v0
  · exact seed175v1
  · exact seed175v2
  · exact seed175v3
  · exact seed175v4
  · exact seed175v5)


private def pack176 : Packet := ⟨199,15,[(40,3), (53,4), (199,15), (5227,394)],[(2,1), (2242,169)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed176v0 : AllGood 176 199 15 (2,1) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed176v1 : AllGood 176 199 15 (2242,169) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done176 : IsSquare 176 ∨ NoPoint 176 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack176 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2242,169)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed176v0
  · exact seed176v1)


private def pack177 : Packet := ⟨62423,4692,[(40,3), (133,10), (306,23), (2581,194), (5468,411), (18985,1427), (62423,4692), (1641983,123419)],[(2,1), (705638,53039)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed177v0 : AllGood 177 62423 4692 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed177v1 : AllGood 177 62423 4692 (705638,53039) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done177 : IsSquare 177 ∨ NoPoint 177 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack177 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (705638,53039)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed177v0
  · exact seed177v1)


private def pack178 : Packet := ⟨1601,120,[(27,2), (40,3), (507,38), (547,41), (1601,120), (42173,3161)],[(2,1), (18158,1361)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed178v0 : AllGood 178 1601 120 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed178v1 : AllGood 178 1601 120 (18158,1361) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done178 : IsSquare 178 ∨ NoPoint 178 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack178 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (18158,1361)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed178v0
  · exact seed178v1)


private def pack179 : Packet := ⟨4190210,313191,[(27,2), (40,3), (67,5), (107,8), (388,29), (2047,153), (26999,2018), (137042,10243), (438125,32747), (575167,42990), (1013292,75737), (1588459,118727), (4190210,313191), (110533919,8261693)],[(2,1), (535,40), (9847,736), (37234,2783), (685210,51215), (47680769,3563828)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v0 : AllGood 179 4190210 313191 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v1 : AllGood 179 4190210 313191 (535,40) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v2 : AllGood 179 4190210 313191 (9847,736) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v3 : AllGood 179 4190210 313191 (37234,2783) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v4 : AllGood 179 4190210 313191 (685210,51215) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v5 : AllGood 179 4190210 313191 (47680769,3563828) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done179 : IsSquare 179 ∨ NoPoint 179 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack179 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (535,40), (9847,736), (37234,2783), (685210,51215), (47680769,3563828)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed179v0
  · exact seed179v1
  · exact seed179v2
  · exact seed179v3
  · exact seed179v4
  · exact seed179v5)


private def pack180 : Packet := ⟨161,12,[(27,2), (67,5), (161,12), (4253,317)],[(2,1), (38,3), (52,4), (268,20), (362,27), (1838,137)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v0 : AllGood 180 161 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v1 : AllGood 180 161 12 (38,3) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v2 : AllGood 180 161 12 (52,4) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v3 : AllGood 180 161 12 (268,20) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v4 : AllGood 180 161 12 (362,27) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v5 : AllGood 180 161 12 (1838,137) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done180 : IsSquare 180 ∨ NoPoint 180 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack180 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (38,3), (52,4), (268,20), (362,27), (1838,137)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed180v0
  · exact seed180v1
  · exact seed180v2
  · exact seed180v3
  · exact seed180v4
  · exact seed180v5)


private def pack181 : Packet := ⟨2469645423824185801,183567298683461940,[(27,2), (121,9), (148,11), (1305,97), (7978,593), (9283,690), (17261,1283), (26544,1973), (43805,3256), (114154,8485), (272113,20226), (386267,28711), (658380,48937), (1044647,77648), (1703027,126585), (11262809,837158), (91805499,6823849), (103068308,7661007), (504078731,37467877), (1111225770,82596761), (29395948751,2184983663), (59903123272,4452564087), (269008441839,19995240011), (328911565111,24447804098), (2900300962727,215577672795), (17730717341473,1317913840868), (20631018304200,1533491513663), (38361735645673,2851405354531), (58992753949873,4384896868194), (97354489595546,7236302222725), (253701733140965,18857501313644), (604757955877476,44951304850013), (858459689018441,63808806163657), (1463217644895917,108760111013670), (2321677333914358,172568917177327), (3784894978810275,281329028190997), (25031047206776008,1860543086323309), (204033272633018339,15165673718777469), (229064319839794347,17026216805100778), (1120290551992195727,83270540939180581), (2469645423824185801,183567298683461940), (65331071571421026553,4856020306709191021)],[(2,1), (167242,12431), (1306870401350498,97138911922751), (28286390214058239538,2102510826457261921)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v0 : AllGood 181 2469645423824185801 183567298683461940 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v1 : AllGood 181 2469645423824185801 183567298683461940 (167242,12431) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v2 : AllGood 181 2469645423824185801 183567298683461940 (1306870401350498,97138911922751) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v3 : AllGood 181 2469645423824185801 183567298683461940 (28286390214058239538,2102510826457261921) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done181 : IsSquare 181 ∨ NoPoint 181 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack181 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (167242,12431), (1306870401350498,97138911922751), (28286390214058239538,2102510826457261921)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed181v0
  · exact seed181v1
  · exact seed181v2
  · exact seed181v3)


private def pack182 : Packet := ⟨27,2,[(27,2), (715,53)],[(2,1), (310,23)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed182v0 : AllGood 182 27 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=45) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed182v1 : AllGood 182 27 2 (310,23) := by
  apply block_cover (width:=48) (blocks:=45) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done182 : IsSquare 182 ∨ NoPoint 182 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack182 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (310,23)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed182v0
  · exact seed182v1)


private def pack183 : Packet := ⟨487,36,[(14,1), (27,2), (230,17), (257,19), (487,36), (12919,955)],[(2,1), (5614,415)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed183v0 : AllGood 183 487 36 (2,1) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed183v1 : AllGood 183 487 36 (5614,415) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done183 : IsSquare 183 ∨ NoPoint 183 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack183 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (5614,415)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed183v0
  · exact seed183v1)


private def pack184 : Packet := ⟨24335,1794,[(14,1), (27,2), (95,7), (217,16), (312,23), (841,62), (1153,85), (3147,232), (10594,781), (13741,1013), (24335,1794), (646451,47657)],[(2,1), (94,7), (366,27), (5982,441), (23182,1709), (281426,20747)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v0 : AllGood 184 24335 1794 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v1 : AllGood 184 24335 1794 (94,7) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v2 : AllGood 184 24335 1794 (366,27) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v3 : AllGood 184 24335 1794 (5982,441) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v4 : AllGood 184 24335 1794 (23182,1709) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v5 : AllGood 184 24335 1794 (281426,20747) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done184 : IsSquare 184 ∨ NoPoint 184 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack184 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (94,7), (366,27), (5982,441), (23182,1709), (281426,20747)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed184v0
  · exact seed184v1
  · exact seed184v2
  · exact seed184v3
  · exact seed184v4
  · exact seed184v5)


theorem checked173 (k : ℕ) (lo : 173≤k) (hi : k<185) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done173
  · exact done174
  · exact done175
  · exact done176
  · exact done177
  · exact done178
  · exact done179
  · exact done180
  · exact done181
  · exact done182
  · exact done183
  · exact done184

#print axioms checked173

end OrdowskiExternalMid.OrdowskiMixed
