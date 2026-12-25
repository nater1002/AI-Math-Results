import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack206 : Packet := ⟨59535,4148,[(29,2), (43,3), (244,17), (3459,241), (17539,1222), (20998,1463), (59535,4148), (1687978,117607)],[(2,1), (735418,51239)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed206v0 : AllGood 206 59535 4148 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed206v1 : AllGood 206 59535 4148 (735418,51239) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done206 : IsSquare 206 ∨ NoPoint 206 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack206 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (735418,51239)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed206v0
  · exact seed206v1)


private def pack207 : Packet := ⟨1151,80,[(29,2), (43,3), (72,5), (187,13), (259,18), (446,31), (1151,80), (32674,2271)],[(2,1), (25,2), (4345,302), (14258,991)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v0 : AllGood 207 1151 80 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v1 : AllGood 207 1151 80 (25,2) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v2 : AllGood 207 1151 80 (4345,302) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v3 : AllGood 207 1151 80 (14258,991) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done207 : IsSquare 207 ∨ NoPoint 207 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack207 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (25,2), (4345,302), (14258,991)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed207v0
  · exact seed207v1
  · exact seed207v2
  · exact seed207v3)


private def pack208 : Packet := ⟨649,45,[(29,2), (72,5), (101,7), (274,19), (649,45), (18446,1279)],[(2,1), (158,11), (418,29), (8062,559)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v0 : AllGood 208 649 45 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v1 : AllGood 208 649 45 (158,11) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v2 : AllGood 208 649 45 (418,29) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v3 : AllGood 208 649 45 (8062,559) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done208 : IsSquare 208 ∨ NoPoint 208 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack208 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (158,11), (418,29), (8062,559)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed208v0
  · exact seed208v1
  · exact seed208v2
  · exact seed208v3)


private def pack209 : Packet := ⟨46551,3220,[(29,2), (159,11), (506,35), (1171,81), (4019,278), (21266,1471), (46551,3220), (1324694,91631)],[(2,1), (1142,79), (4178,289), (579878,40111)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v0 : AllGood 209 46551 3220 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v1 : AllGood 209 46551 3220 (1142,79) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v2 : AllGood 209 46551 3220 (4178,289) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v3 : AllGood 209 46551 3220 (579878,40111) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed210v1 : AllGood 210 29 2 (362,25) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v1 : AllGood 211 278354373650 19162705353 (9282,639) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v2 : AllGood 211 278354373650 19162705353 (2763047,190216) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v3 : AllGood 211 278354373650 19162705353 (10426778,717809) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v4 : AllGood 211 278354373650 19162705353 (3103820337,213675804) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v5 : AllGood 211 278354373650 19162705353 (3486622082183,240028962944) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v1 : AllGood 212 66249 4550 (320,22) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v2 : AllGood 212 66249 4550 (422,29) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v3 : AllGood 212 66249 4550 (16322,1121) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v4 : AllGood 212 66249 4550 (21520,1478) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v5 : AllGood 212 66249 4550 (832102,57149) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v1 : AllGood 213 194399 13320 (2554,175) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v2 : AllGood 213 194399 13320 (7954,545) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v3 : AllGood 213 194399 13320 (2448362,167759) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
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


theorem checked206 (k : ℕ) (lo : 206≤k) (hi : k<214) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done206
  · exact done207
  · exact done208
  · exact done209
  · exact done210
  · exact done211
  · exact done212
  · exact done213


#print axioms checked206
end Ordowski224.R3Ext.OrdowskiThree
