import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack161 : Packet := ⟨11775,928,[(13,1), (38,3), (165,13), (203,16), (571,45), (774,61), (3667,289), (8108,639), (11775,928), (290708,22911)],[(2,1), (125858,9919)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed161v0 : AllGood 161 11775 928 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed161v1 : AllGood 161 11775 928 (125858,9919) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed162v1 : AllGood 162 19601 1540 (210278,16521) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v1 : AllGood 163 64080026 5019135 (817,64) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v2 : AllGood 163 64080026 5019135 (6235078,488369) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v3 : AllGood 163 64080026 5019135 (689958953,54041756) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v1 : AllGood 164 2049 160 (166,13) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v2 : AllGood 164 2049 160 (986,77) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v3 : AllGood 164 2049 160 (22142,1729) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v1 : AllGood 165 1079 84 (218,17) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v2 : AllGood 165 1079 84 (398,31) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v3 : AllGood 165 1079 84 (11702,911) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v1 : AllGood 166 1700902565 132015642 (1662,129) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v2 : AllGood 166 1700902565 132015642 (371178,28809) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v3 : AllGood 166 1700902565 132015642 (82894758,6433881) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v4 : AllGood 166 1700902565 132015642 (18512791442,1436871281) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed167v1 : AllGood 167 168 13 (1835,142) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=55) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed168v1 : AllGood 168 13 1 (142,11) := by
  apply block_cover (width:=48) (blocks:=55) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack170 : Packet := ⟨339,26,[(339,26), (8827,677)],[(2,1), (3742,287)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed170v0 : AllGood 170 339 26 (2,1) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed170v1 : AllGood 170 339 26 (3742,287) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done170 : IsSquare 170 ∨ NoPoint 170 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack170 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (3742,287)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed170v0
  · exact seed170v1)


private def pack171 : Packet := ⟨170,13,[(170,13), (4433,339)],[(2,1), (1883,144)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed171v0 : AllGood 171 170 13 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed171v1 : AllGood 171 170 13 (1883,144) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done171 : IsSquare 171 ∨ NoPoint 171 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack171 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1883,144)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed171v0
  · exact seed171v1)


private def pack172 : Packet := ⟨24248647,1848942,[(105,8), (118,9), (341,26), (800,61), (1141,87), (1941,148), (6964,531), (43725,3334), (138139,10533), (181864,13867), (320003,24400), (821870,62667), (1963743,149734), (2785613,212401), (24248647,1848942), (633250435,48284893)],[(2,1), (170,13), (1718,131), (38702,2951), (52630,4013), (1185598,90401), (11964322,912271), (269520730,20550763)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v0 : AllGood 172 24248647 1848942 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v1 : AllGood 172 24248647 1848942 (170,13) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v2 : AllGood 172 24248647 1848942 (1718,131) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v3 : AllGood 172 24248647 1848942 (38702,2951) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v4 : AllGood 172 24248647 1848942 (52630,4013) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v5 : AllGood 172 24248647 1848942 (1185598,90401) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v6 : AllGood 172 24248647 1848942 (11964322,912271) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v7 : AllGood 172 24248647 1848942 (269520730,20550763) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done172 : IsSquare 172 ∨ NoPoint 172 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack172 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (170,13), (1718,131), (38702,2951), (52630,4013), (1185598,90401), (11964322,912271), (269520730,20550763)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed172v0
  · exact seed172v1
  · exact seed172v2
  · exact seed172v3
  · exact seed172v4
  · exact seed172v5
  · exact seed172v6
  · exact seed172v7)


theorem checked161 (k : ℕ) (lo : 161≤k) (hi : k<173) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done161
  · exact done162
  · exact done163
  · exact done164
  · exact done165
  · exact done166
  · exact done167
  · exact done168
  · exact done169
  · exact done170
  · exact done171
  · exact done172

#print axioms checked161

end OrdowskiExternalMid.OrdowskiMixed
