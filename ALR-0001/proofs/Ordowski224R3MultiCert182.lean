import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack182 : Packet := ⟨27,2,[(27,2), (715,53)],[(2,1), (310,23)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed182v0 : AllGood 182 27 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed182v1 : AllGood 182 27 2 (310,23) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed183v1 : AllGood 183 487 36 (5614,415) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v1 : AllGood 184 24335 1794 (94,7) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v2 : AllGood 184 24335 1794 (366,27) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v3 : AllGood 184 24335 1794 (5982,441) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v4 : AllGood 184 24335 1794 (23182,1709) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v5 : AllGood 184 24335 1794 (281426,20747) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack185 : Packet := ⟨9249,680,[(14,1), (27,2), (41,3), (68,5), (1809,133), (1877,138), (3686,271), (5563,409), (9249,680), (246037,18089)],[(2,1), (107302,7889)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed185v0 : AllGood 185 9249 680 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed185v1 : AllGood 185 9249 680 (107302,7889) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done185 : IsSquare 185 ∨ NoPoint 185 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack185 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (107302,7889)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed185v0
  · exact seed185v1)


private def pack186 : Packet := ⟨7501,550,[(14,1), (27,2), (41,3), (150,11), (641,47), (2073,152), (2714,199), (4787,351), (7501,550), (199813,14651)],[(2,1), (122,9), (5578,409), (87298,6401)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v0 : AllGood 186 7501 550 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v1 : AllGood 186 7501 550 (122,9) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v2 : AllGood 186 7501 550 (5578,409) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v3 : AllGood 186 7501 550 (87298,6401) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done186 : IsSquare 186 ∨ NoPoint 186 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack186 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (122,9), (5578,409), (87298,6401)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed186v0
  · exact seed186v1
  · exact seed186v2
  · exact seed186v3)


private def pack187 : Packet := ⟨1682,123,[(14,1), (41,3), (547,40), (1135,83), (1682,123), (44867,3281)],[(2,1), (53,4), (2858,209), (19637,1436)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v0 : AllGood 187 1682 123 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v1 : AllGood 187 1682 123 (53,4) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v2 : AllGood 187 1682 123 (2858,209) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v3 : AllGood 187 1682 123 (19637,1436) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done187 : IsSquare 187 ∨ NoPoint 187 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack187 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (53,4), (2858,209), (19637,1436)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed187v0
  · exact seed187v1
  · exact seed187v2
  · exact seed187v3)


private def pack188 : Packet := ⟨4607,336,[(14,1), (41,3), (96,7), (617,45), (1330,97), (3277,239), (4607,336), (123059,8975)],[(2,1), (562,41), (754,55), (53954,3935)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v0 : AllGood 188 4607 336 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v1 : AllGood 188 4607 336 (562,41) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v2 : AllGood 188 4607 336 (754,55) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v3 : AllGood 188 4607 336 (53954,3935) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done188 : IsSquare 188 ∨ NoPoint 188 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack188 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (562,41), (754,55), (53954,3935)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed188v0
  · exact seed188v1
  · exact seed188v2
  · exact seed188v3)


private def pack189 : Packet := ⟨55,4,[(14,1), (41,3), (55,4), (1471,107)],[(2,1), (646,47)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed189v0 : AllGood 189 55 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed189v1 : AllGood 189 55 4 (646,47) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done189 : IsSquare 189 ∨ NoPoint 189 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack189 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (646,47)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed189v0
  · exact seed189v1)


private def pack190 : Packet := ⟨52021,3774,[(14,1), (55,4), (69,5), (124,9), (193,14), (510,37), (1213,88), (2936,213), (4149,301), (7085,514), (11234,815), (40787,2959), (52021,3774), (1393333,101083)],[(2,1), (758,55), (6382,463), (613018,44473)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v0 : AllGood 190 52021 3774 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v1 : AllGood 190 52021 3774 (758,55) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v2 : AllGood 190 52021 3774 (6382,463) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v3 : AllGood 190 52021 3774 (613018,44473) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done190 : IsSquare 190 ∨ NoPoint 190 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack190 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (758,55), (6382,463), (613018,44473)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed190v0
  · exact seed190v1
  · exact seed190v2
  · exact seed190v3)


private def pack191 : Packet := ⟨8994000,650783,[(14,1), (69,5), (83,6), (152,11), (539,39), (1230,89), (2999,217), (40217,2910), (83433,6037), (207083,14984), (704682,50989), (911765,65973), (1616447,116962), (7377553,533821), (8994000,650783), (241221553,17454179)],[(2,1), (193,14), (4351742,314881), (106311553,7692434)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v0 : AllGood 191 8994000 650783 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v1 : AllGood 191 8994000 650783 (193,14) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v2 : AllGood 191 8994000 650783 (4351742,314881) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v3 : AllGood 191 8994000 650783 (106311553,7692434) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done191 : IsSquare 191 ∨ NoPoint 191 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack191 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (193,14), (4351742,314881), (106311553,7692434)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed191v0
  · exact seed191v1
  · exact seed191v2
  · exact seed191v3)


private def pack192 : Packet := ⟨97,7,[(14,1), (83,6), (97,7), (2605,188)],[(2,1), (82,6), (110,8), (1150,83)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v0 : AllGood 192 97 7 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v1 : AllGood 192 97 7 (82,6) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v2 : AllGood 192 97 7 (110,8) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v3 : AllGood 192 97 7 (1150,83) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done192 : IsSquare 192 ∨ NoPoint 192 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack192 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (82,6), (110,8), (1150,83)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed192v0
  · exact seed192v1
  · exact seed192v2
  · exact seed192v3)


private def pack193 : Packet := ⟨6224323426849,448036604040,[(14,1), (125,9), (389,28), (903,65), (1292,93), (4779,344), (15629,1125), (20408,1469), (56445,4063), (189743,13658), (1574389,113327), (1764132,126985), (47441821,3414937), (49205953,3541922), (441089445,31750313), (1372474288,98792861), (3186038021,229336035), (4558512309,328128896), (16861574948,1213722723), (55143237153,3969297065), (72004812101,5183019788), (199152861355,14335336641), (669463396166,48189029711), (5554860030683,399847574329), (6224323426849,448036604040), (167387269128757,12048799279369)],[(2,1), (1542,111), (399894,28785), (5671882,408271), (103704302,7464799), (1470886194,105876705), (381444147762,27456950559), (74022417726022,5328250218769)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v0 : AllGood 193 6224323426849 448036604040 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v1 : AllGood 193 6224323426849 448036604040 (1542,111) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v2 : AllGood 193 6224323426849 448036604040 (399894,28785) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v3 : AllGood 193 6224323426849 448036604040 (5671882,408271) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v4 : AllGood 193 6224323426849 448036604040 (103704302,7464799) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v5 : AllGood 193 6224323426849 448036604040 (1470886194,105876705) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v6 : AllGood 193 6224323426849 448036604040 (381444147762,27456950559) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v7 : AllGood 193 6224323426849 448036604040 (74022417726022,5328250218769) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done193 : IsSquare 193 ∨ NoPoint 193 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack193 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1542,111), (399894,28785), (5671882,408271), (103704302,7464799), (1470886194,105876705), (381444147762,27456950559), (74022417726022,5328250218769)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed193v0
  · exact seed193v1
  · exact seed193v2
  · exact seed193v3
  · exact seed193v4
  · exact seed193v5
  · exact seed193v6
  · exact seed193v7)


theorem checked182 (k : ℕ) (lo : 182≤k) (hi : k<194) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done182
  · exact done183
  · exact done184
  · exact done185
  · exact done186
  · exact done187
  · exact done188
  · exact done189
  · exact done190
  · exact done191
  · exact done192
  · exact done193


#print axioms checked182
end Ordowski224.R3Ext.OrdowskiThree
