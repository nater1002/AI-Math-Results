import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack209 : Packet := ⟨46551,3220,[(29,2), (159,11), (506,35), (1171,81), (4019,278), (21266,1471), (46551,3220), (1324694,91631)],[(2,1), (1142,79), (4178,289), (579878,40111)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v0 : AllGood 209 46551 3220 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v1 : AllGood 209 46551 3220 (1142,79) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v2 : AllGood 209 46551 3220 (4178,289) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v3 : AllGood 209 46551 3220 (579878,40111) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done209 : IsSquare 209 ∨ NoPoint 209 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack209 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1142,79), (4178,289), (579878,40111)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed209v0
  · exact seed209v1
  · exact seed209v2
  · exact seed209v3)


private def pack210 : Packet := ⟨29,2,[(29,2), (826,57)],[(2,1), (362,25)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed210v0 : AllGood 210 29 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=47) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed210v1 : AllGood 210 29 2 (362,25) := by
  apply block_cover (width:=48) (blocks:=47) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done210 : IsSquare 210 ∨ NoPoint 210 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack210 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (362,25)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed210v0
  · exact seed210v1)


private def pack211 : Packet := ⟨278354373650,19162705353,[(15,1), (29,2), (276,19), (1409,97), (1685,116), (4779,329), (11243,774), (16022,1103), (27265,1877), (125082,8611), (402511,27710), (527593,36321), (7261220,499883), (7788813,536204), (30627659,2108495), (130299449,8970184), (160927108,11078679), (291226557,20048863), (743380222,51176405), (1777987001,122401673), (2521367223,173578078), (14384823116,990292063), (131984775267,9086206645), (146369598383,10076498708), (278354373650,19162705353), (7940292060583,546632248592)],[(2,1), (9282,639), (2763047,190216), (10426778,717809), (3103820337,213675804), (3486622082183,240028962944)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v0 : AllGood 211 278354373650 19162705353 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v1 : AllGood 211 278354373650 19162705353 (9282,639) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v2 : AllGood 211 278354373650 19162705353 (2763047,190216) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v3 : AllGood 211 278354373650 19162705353 (10426778,717809) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v4 : AllGood 211 278354373650 19162705353 (3103820337,213675804) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v5 : AllGood 211 278354373650 19162705353 (3486622082183,240028962944) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done211 : IsSquare 211 ∨ NoPoint 211 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack211 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (9282,639), (2763047,190216), (10426778,717809), (3103820337,213675804), (3486622082183,240028962944)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed211v0
  · exact seed211v1
  · exact seed211v2
  · exact seed211v3
  · exact seed211v4
  · exact seed211v5)


private def pack212 : Packet := ⟨66249,4550,[(15,1), (29,2), (102,7), (131,9), (233,16), (364,25), (2417,166), (2781,191), (5198,357), (7979,548), (29135,2001), (37114,2549), (66249,4550), (1892086,129949)],[(2,1), (320,22), (422,29), (16322,1121), (21520,1478), (832102,57149)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v0 : AllGood 212 66249 4550 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v1 : AllGood 212 66249 4550 (320,22) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v2 : AllGood 212 66249 4550 (422,29) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v3 : AllGood 212 66249 4550 (16322,1121) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v4 : AllGood 212 66249 4550 (21520,1478) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v5 : AllGood 212 66249 4550 (832102,57149) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done212 : IsSquare 212 ∨ NoPoint 212 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack212 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (320,22), (422,29), (16322,1121), (21520,1478), (832102,57149)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed212v0
  · exact seed212v1
  · exact seed212v2
  · exact seed212v3
  · exact seed212v4
  · exact seed212v5)


private def pack213 : Packet := ⟨194399,13320,[(15,1), (29,2), (73,5), (467,32), (540,37), (4787,328), (5327,365), (36749,2518), (78825,5401), (115574,7919), (194399,13320), (5558746,380879)],[(2,1), (2554,175), (7954,545), (2448362,167759)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v0 : AllGood 213 194399 13320 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v1 : AllGood 213 194399 13320 (2554,175) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v2 : AllGood 213 194399 13320 (7954,545) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v3 : AllGood 213 194399 13320 (2448362,167759) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done213 : IsSquare 213 ∨ NoPoint 213 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack213 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2554,175), (7954,545), (2448362,167759)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed213v0
  · exact seed213v1
  · exact seed213v2
  · exact seed213v3)


private def pack214 : Packet := ⟨695359189925,47533775646,[(15,1), (29,2), (44,3), (117,8), (395,27), (512,35), (2443,167), (22499,1538), (24942,1705), (47441,3243), (262147,17920), (833882,57003), (11936495,815962), (36643367,2504889), (195153330,13340407), (231796697,15845296), (426950027,29185703), (4074346940,278516623), (16724337787,1143252195), (20798684727,1421768818), (79120391968,5408558649), (179039468663,12238886116), (258159860631,17647444765), (437199329294,29886330881), (695359189925,47533775646), (19907256647194,1360832048969)],[(2,1), (6422,439), (65054,4447), (1453058,99329), (50247626,3434857), (1122340118,76721591), (11369140766,777178463), (8781509608394,600291638633)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v0 : AllGood 214 695359189925 47533775646 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v1 : AllGood 214 695359189925 47533775646 (6422,439) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v2 : AllGood 214 695359189925 47533775646 (65054,4447) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v3 : AllGood 214 695359189925 47533775646 (1453058,99329) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v4 : AllGood 214 695359189925 47533775646 (50247626,3434857) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v5 : AllGood 214 695359189925 47533775646 (1122340118,76721591) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v6 : AllGood 214 695359189925 47533775646 (11369140766,777178463) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v7 : AllGood 214 695359189925 47533775646 (8781509608394,600291638633) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done214 : IsSquare 214 ∨ NoPoint 214 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack214 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (6422,439), (65054,4447), (1453058,99329), (50247626,3434857), (1122340118,76721591), (11369140766,777178463), (8781509608394,600291638633)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed214v0
  · exact seed214v1
  · exact seed214v2
  · exact seed214v3
  · exact seed214v4
  · exact seed214v5
  · exact seed214v6
  · exact seed214v7)


private def pack215 : Packet := ⟨44,3,[(15,1), (29,2), (44,3), (1261,86)],[(2,1), (557,38)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed215v0 : AllGood 215 44 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=43) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed215v1 : AllGood 215 44 3 (557,38) := by
  apply block_cover (width:=48) (blocks:=43) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done215 : IsSquare 215 ∨ NoPoint 215 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack215 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (557,38)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed215v0
  · exact seed215v1)


private def pack216 : Packet := ⟨485,33,[(15,1), (44,3), (147,10), (338,23), (485,33), (13918,947)],[(2,1), (6158,419)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed216v0 : AllGood 216 485 33 (2,1) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed216v1 : AllGood 216 485 33 (6158,419) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done216 : IsSquare 216 ∨ NoPoint 216 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack216 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (6158,419)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed216v0
  · exact seed216v1)


private def pack217 : Packet := ⟨3844063,260952,[(15,1), (44,3), (59,4), (162,11), (221,15), (383,26), (3668,249), (15055,1022), (139163,9447), (154218,10469), (293381,19916), (740980,50301), (1034361,70217), (2809702,190735), (3844063,260952), (110443466,7497391)],[(2,1), (250,17), (1636178,111071), (48938458,3322159)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed217v0 : AllGood 217 3844063 260952 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed217v1 : AllGood 217 3844063 260952 (250,17) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed217v2 : AllGood 217 3844063 260952 (1636178,111071) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed217v3 : AllGood 217 3844063 260952 (48938458,3322159) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done217 : IsSquare 217 ∨ NoPoint 217 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack217 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (250,17), (1636178,111071), (48938458,3322159)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed217v0
  · exact seed217v1
  · exact seed217v2
  · exact seed217v3)


private def pack218 : Packet := ⟨126003,8534,[(15,1), (59,4), (192,13), (251,17), (7220,489), (7471,506), (29633,2007), (96370,6527), (126003,8534), (3624454,245479)],[(2,1), (1608406,108935)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed218v0 : AllGood 218 126003 8534 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed218v1 : AllGood 218 126003 8534 (1608406,108935) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done218 : IsSquare 218 ∨ NoPoint 218 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack218 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1608406,108935)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed218v0
  · exact seed218v1)


private def pack219 : Packet := ⟨74,5,[(15,1), (59,4), (74,5), (2131,144)],[(2,1), (947,64)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed219v0 : AllGood 219 74 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed219v1 : AllGood 219 74 5 (947,64) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done219 : IsSquare 219 ∨ NoPoint 219 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack219 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (947,64)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed219v0
  · exact seed219v1)


private def pack220 : Packet := ⟨89,6,[(15,1), (74,5), (89,6), (2566,173)],[(2,1), (42,3), (222,15), (1142,77)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed220v0 : AllGood 220 89 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed220v1 : AllGood 220 89 6 (42,3) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed220v2 : AllGood 220 89 6 (222,15) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed220v3 : AllGood 220 89 6 (1142,77) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done220 : IsSquare 220 ∨ NoPoint 220 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack220 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (42,3), (222,15), (1142,77)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed220v0
  · exact seed220v1
  · exact seed220v2
  · exact seed220v3)


theorem checked209 (k : ℕ) (lo : 209≤k) (hi : k<221) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done209
  · exact done210
  · exact done211
  · exact done212
  · exact done213
  · exact done214
  · exact done215
  · exact done216
  · exact done217
  · exact done218
  · exact done219
  · exact done220

#print axioms checked209

end OrdowskiExternalMid.OrdowskiMixed
