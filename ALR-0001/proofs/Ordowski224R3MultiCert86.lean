import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack86 : Packet := ⟨10405,1122,[(28,3), (37,4), (65,7), (102,11), (881,95), (983,106), (1864,201), (2847,307), (10405,1122), (190137,20503)],[(2,1), (75682,8161)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed86v0 : AllGood 86 10405 1122 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed86v1 : AllGood 86 10405 1122 (75682,8161) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done86 : IsSquare 86 ∨ NoPoint 86 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack86 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (75682,8161)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed86v0
  · exact seed86v1)


private def pack87 : Packet := ⟨28,3,[(28,3), (513,55)],[(2,1), (205,22)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed87v0 : AllGood 87 28 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed87v1 : AllGood 87 28 3 (205,22) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done87 : IsSquare 87 ∨ NoPoint 87 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack87 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (205,22)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed87v0
  · exact seed87v1)


private def pack88 : Packet := ⟨197,21,[(19,2), (28,3), (47,5), (75,8), (197,21), (3621,386)],[(2,1), (46,5), (178,19), (1454,155)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v0 : AllGood 88 197 21 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v1 : AllGood 88 197 21 (46,5) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v2 : AllGood 88 197 21 (178,19) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v3 : AllGood 88 197 21 (1454,155) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done88 : IsSquare 88 ∨ NoPoint 88 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack88 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (46,5), (178,19), (1454,155)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed88v0
  · exact seed88v1
  · exact seed88v2
  · exact seed88v3)


private def pack89 : Packet := ⟨500001,53000,[(19,2), (66,7), (217,23), (500,53), (9217,977), (18934,2007), (66019,6998), (216991,23001), (500001,53000), (9217009,977001)],[(2,1), (1066,113), (19934,2113), (3716998,394001)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v0 : AllGood 89 500001 53000 (2,1) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v1 : AllGood 89 500001 53000 (1066,113) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v2 : AllGood 89 500001 53000 (19934,2113) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v3 : AllGood 89 500001 53000 (3716998,394001) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done89 : IsSquare 89 ∨ NoPoint 89 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack89 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1066,113), (19934,2113), (3716998,394001)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed89v0
  · exact seed89v1
  · exact seed89v2
  · exact seed89v3)


private def pack90 : Packet := ⟨19,2,[(19,2), (351,37)],[(2,1), (142,15)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed90v0 : AllGood 90 19 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed90v1 : AllGood 90 19 2 (142,15) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done90 : IsSquare 90 ∨ NoPoint 90 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack90 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (142,15)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed90v0
  · exact seed90v1)


private def pack91 : Packet := ⟨1574,165,[(10,1), (19,2), (105,11), (124,13), (725,76), (849,89), (1574,165), (29181,3059)],[(2,1), (37,4), (1822,191), (11867,1244)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v0 : AllGood 91 1574 165 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v1 : AllGood 91 1574 165 (37,4) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v2 : AllGood 91 1574 165 (1822,191) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v3 : AllGood 91 1574 165 (11867,1244) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done91 : IsSquare 91 ∨ NoPoint 91 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack91 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (37,4), (1822,191), (11867,1244)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed91v0
  · exact seed91v1
  · exact seed91v2
  · exact seed91v3)


private def pack92 : Packet := ⟨1151,120,[(10,1), (19,2), (48,5), (211,22), (470,49), (681,71), (1151,120), (21399,2231)],[(2,1), (182,19), (278,29), (8738,911)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v0 : AllGood 92 1151 120 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v1 : AllGood 92 1151 120 (182,19) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v2 : AllGood 92 1151 120 (278,29) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v3 : AllGood 92 1151 120 (8738,911) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done92 : IsSquare 92 ∨ NoPoint 92 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack92 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (182,19), (278,29), (8738,911)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed92v0
  · exact seed92v1
  · exact seed92v2
  · exact seed92v3)


private def pack93 : Packet := ⟨12151,1260,[(10,1), (19,2), (29,3), (135,14), (839,87), (3491,362), (4330,449), (7821,811), (12151,1260), (226539,23491)],[(2,1), (92878,9631)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed93v0 : AllGood 93 12151 1260 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed93v1 : AllGood 93 12151 1260 (92878,9631) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done93 : IsSquare 93 ∨ NoPoint 93 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack93 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (92878,9631)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed93v0
  · exact seed93v1)


private def pack94 : Packet := ⟨2143295,221064,[(10,1), (29,3), (97,10), (126,13), (223,23), (1241,128), (1464,151), (12953,1336), (14417,1487), (85038,8771), (99455,10258), (184493,19029), (652934,67345), (1490361,153719), (2143295,221064), (40069671,4132871)],[(2,1), (378,39), (3946,407), (24442,2521), (255114,26313), (16493426,1701167)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v0 : AllGood 94 2143295 221064 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v1 : AllGood 94 2143295 221064 (378,39) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v2 : AllGood 94 2143295 221064 (3946,407) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v3 : AllGood 94 2143295 221064 (24442,2521) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v4 : AllGood 94 2143295 221064 (255114,26313) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v5 : AllGood 94 2143295 221064 (16493426,1701167) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done94 : IsSquare 94 ∨ NoPoint 94 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack94 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (378,39), (3946,407), (24442,2521), (255114,26313), (16493426,1701167)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed94v0
  · exact seed94v1
  · exact seed94v2
  · exact seed94v3
  · exact seed94v4
  · exact seed94v5)


private def pack95 : Packet := ⟨39,4,[(10,1), (29,3), (39,4), (731,75)],[(2,1), (17,2), (97,10), (302,31)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v0 : AllGood 95 39 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v1 : AllGood 95 39 4 (17,2) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v2 : AllGood 95 39 4 (97,10) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v3 : AllGood 95 39 4 (302,31) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done95 : IsSquare 95 ∨ NoPoint 95 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack95 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (17,2), (97,10), (302,31)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed95v0
  · exact seed95v1
  · exact seed95v2
  · exact seed95v3)


private def pack96 : Packet := ⟨49,5,[(10,1), (39,4), (49,5), (921,94)],[(2,1), (38,4), (58,6), (382,39)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v0 : AllGood 96 49 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v1 : AllGood 96 49 5 (38,4) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v2 : AllGood 96 49 5 (58,6) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v3 : AllGood 96 49 5 (382,39) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done96 : IsSquare 96 ∨ NoPoint 96 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack96 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (38,4), (58,6), (382,39)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed96v0
  · exact seed96v1
  · exact seed96v2
  · exact seed96v3)


private def pack97 : Packet := ⟨62809633,6377352,[(10,1), (59,6), (69,7), (128,13), (197,20), (325,33), (522,53), (847,86), (4757,483), (5604,569), (105629,10725), (111233,11294), (661794,67195), (773027,78489), (1434821,145684), (2207848,224173), (3642669,369857), (5850517,594030), (9493186,963887), (53316447,5413465), (62809633,6377352), (1183889841,120205801)],[(2,1), (778,79), (3753902,381151), (492983878,50054929)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v0 : AllGood 97 62809633 6377352 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v1 : AllGood 97 62809633 6377352 (778,79) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v2 : AllGood 97 62809633 6377352 (3753902,381151) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v3 : AllGood 97 62809633 6377352 (492983878,50054929) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done97 : IsSquare 97 ∨ NoPoint 97 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack97 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (778,79), (3753902,381151), (492983878,50054929)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed97v0
  · exact seed97v1
  · exact seed97v2
  · exact seed97v3)


theorem checked86 (k : ℕ) (lo : 86≤k) (hi : k<98) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done86
  · exact done87
  · exact done88
  · exact done89
  · exact done90
  · exact done91
  · exact done92
  · exact done93
  · exact done94
  · exact done95
  · exact done96
  · exact done97


#print axioms checked86
end Ordowski224.R3Ext.OrdowskiThree
