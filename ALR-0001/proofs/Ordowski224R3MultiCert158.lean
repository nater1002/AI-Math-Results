import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack158 : Packet := ⟨7743,616,[(13,1), (25,2), (88,7), (1081,86), (3331,265), (4412,351), (7743,616), (190244,15135)],[(2,1), (314,25), (1898,151), (81842,6511)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v0 : AllGood 158 7743 616 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v1 : AllGood 158 7743 616 (314,25) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v2 : AllGood 158 7743 616 (1898,151) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v3 : AllGood 158 7743 616 (81842,6511) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done158 : IsSquare 158 ∨ NoPoint 158 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack158 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (314,25), (1898,151), (81842,6511)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed158v0
  · exact seed158v1
  · exact seed158v2
  · exact seed158v3)


private def pack159 : Packet := ⟨1324,105,[(13,1), (25,2), (38,3), (63,5), (227,18), (290,23), (517,41), (807,64), (1324,105), (32583,2584)],[(2,1), (214,17), (479,38), (14047,1114)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v0 : AllGood 159 1324 105 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v1 : AllGood 159 1324 105 (214,17) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v2 : AllGood 159 1324 105 (479,38) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v3 : AllGood 159 1324 105 (14047,1114) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done159 : IsSquare 159 ∨ NoPoint 159 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack159 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (214,17), (479,38), (14047,1114)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed159v0
  · exact seed159v1
  · exact seed159v2
  · exact seed159v3)


private def pack160 : Packet := ⟨721,57,[(13,1), (25,2), (38,3), (215,17), (253,20), (468,37), (721,57), (17772,1405)],[(2,1), (22,2), (62,5), (202,16), (278,22), (898,71), (2378,188), (7678,607)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v0 : AllGood 160 721 57 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v1 : AllGood 160 721 57 (22,2) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v2 : AllGood 160 721 57 (62,5) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v3 : AllGood 160 721 57 (202,16) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v4 : AllGood 160 721 57 (278,22) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v5 : AllGood 160 721 57 (898,71) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v6 : AllGood 160 721 57 (2378,188) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v7 : AllGood 160 721 57 (7678,607) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done160 : IsSquare 160 ∨ NoPoint 160 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack160 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (22,2), (62,5), (202,16), (278,22), (898,71), (2378,188), (7678,607)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed160v0
  · exact seed160v1
  · exact seed160v2
  · exact seed160v3
  · exact seed160v4
  · exact seed160v5
  · exact seed160v6
  · exact seed160v7)


private def pack161 : Packet := ⟨11775,928,[(13,1), (38,3), (165,13), (203,16), (571,45), (774,61), (3667,289), (8108,639), (11775,928), (290708,22911)],[(2,1), (125858,9919)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed161v0 : AllGood 161 11775 928 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed161v1 : AllGood 161 11775 928 (125858,9919) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done161 : IsSquare 161 ∨ NoPoint 161 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack161 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (125858,9919)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed161v0
  · exact seed161v1)


private def pack162 : Packet := ⟨19601,1540,[(13,1), (38,3), (51,4), (140,11), (1731,136), (3602,283), (5333,419), (14268,1121), (19601,1540), (484692,38081)],[(2,1), (210278,16521)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed162v0 : AllGood 162 19601 1540 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed162v1 : AllGood 162 19601 1540 (210278,16521) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done162 : IsSquare 162 ∨ NoPoint 162 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack162 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (210278,16521)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed162v0
  · exact seed162v1)


private def pack163 : Packet := ⟨64080026,5019135,[(13,1), (51,4), (166,13), (383,30), (549,43), (932,73), (7073,554), (8005,627), (95128,7451), (103133,8078), (817059,63997), (920192,72075), (1737251,136072), (4394694,344219), (14921333,1168729), (49158693,3850406), (64080026,5019135), (1587079317,124309646)],[(2,1), (817,64), (6235078,488369), (689958953,54041756)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v0 : AllGood 163 64080026 5019135 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v1 : AllGood 163 64080026 5019135 (817,64) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v2 : AllGood 163 64080026 5019135 (6235078,488369) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v3 : AllGood 163 64080026 5019135 (689958953,54041756) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done163 : IsSquare 163 ∨ NoPoint 163 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack163 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (817,64), (6235078,488369), (689958953,54041756)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed163v0
  · exact seed163v1
  · exact seed163v2
  · exact seed163v3)


private def pack164 : Packet := ⟨2049,160,[(13,1), (64,5), (397,31), (1652,129), (2049,160), (50828,3969)],[(2,1), (166,13), (986,77), (22142,1729)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v0 : AllGood 164 2049 160 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v1 : AllGood 164 2049 160 (166,13) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v2 : AllGood 164 2049 160 (986,77) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v3 : AllGood 164 2049 160 (22142,1729) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done164 : IsSquare 164 ∨ NoPoint 164 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack164 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (166,13), (986,77), (22142,1729)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed164v0
  · exact seed164v1
  · exact seed164v2
  · exact seed164v3)


private def pack165 : Packet := ⟨1079,84,[(13,1), (77,6), (167,13), (912,71), (1079,84), (26808,2087)],[(2,1), (218,17), (398,31), (11702,911)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v0 : AllGood 165 1079 84 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v1 : AllGood 165 1079 84 (218,17) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v2 : AllGood 165 1079 84 (398,31) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v3 : AllGood 165 1079 84 (11702,911) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done165 : IsSquare 165 ∨ NoPoint 165 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack165 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (218,17), (398,31), (11702,911)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed165v0
  · exact seed165v1
  · exact seed165v2
  · exact seed165v3)


private def pack166 : Packet := ⟨1700902565,132015642,[(13,1), (103,8), (116,9), (219,17), (335,26), (889,69), (3891,302), (4780,371), (18231,1415), (41242,3201), (513135,39827), (1067512,82855), (3715671,288392), (4783183,371247), (22848403,1773380), (50479989,3918007), (73328392,5691387), (123808381,9609394), (197136773,15300781), (1503765792,116714861), (1700902565,132015642), (42325427352,3285090269)],[(2,1), (1662,129), (371178,28809), (82894758,6433881), (18512791442,1436871281)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v0 : AllGood 166 1700902565 132015642 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v1 : AllGood 166 1700902565 132015642 (1662,129) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v2 : AllGood 166 1700902565 132015642 (371178,28809) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v3 : AllGood 166 1700902565 132015642 (82894758,6433881) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v4 : AllGood 166 1700902565 132015642 (18512791442,1436871281) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done166 : IsSquare 166 ∨ NoPoint 166 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack166 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1662,129), (371178,28809), (82894758,6433881), (18512791442,1436871281)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact seed166v0
  · exact seed166v1
  · exact seed166v2
  · exact seed166v3
  · exact seed166v4)


private def pack167 : Packet := ⟨168,13,[(13,1), (155,12), (168,13), (4187,324)],[(2,1), (1835,142)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed167v0 : AllGood 167 168 13 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed167v1 : AllGood 167 168 13 (1835,142) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done167 : IsSquare 167 ∨ NoPoint 167 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack167 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1835,142)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed167v0
  · exact seed167v1)


private def pack168 : Packet := ⟨13,1,[(13,1), (324,25)],[(2,1), (142,11)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed168v0 : AllGood 168 13 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed168v1 : AllGood 168 13 1 (142,11) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done168 : IsSquare 168 ∨ NoPoint 168 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack168 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (142,11)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed168v0
  · exact seed168v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done169 : IsSquare 169 ∨ NoPoint 169 := Or.inl ⟨13,by decide⟩


theorem checked158 (k : ℕ) (lo : 158≤k) (hi : k<170) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done158
  · exact done159
  · exact done160
  · exact done161
  · exact done162
  · exact done163
  · exact done164
  · exact done165
  · exact done166
  · exact done167
  · exact done168
  · exact done169


#print axioms checked158
end Ordowski224.R3Ext.OrdowskiThree
