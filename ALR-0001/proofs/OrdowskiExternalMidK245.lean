import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack245 : Packet := ⟨51841,3312,[(16,1), (31,2), (47,3), (360,23), (2207,141), (15809,1010), (18016,1151), (33825,2161), (51841,3312), (1589055,101521)],[(2,1), (707758,45217)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed245v0 : AllGood 245 51841 3312 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed245v1 : AllGood 245 51841 3312 (707758,45217) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done245 : IsSquare 245 ∨ NoPoint 245 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack245 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (707758,45217)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed245v0
  · exact seed245v1)


private def pack246 : Packet := ⟨88805,5662,[(16,1), (47,3), (251,16), (298,19), (4423,282), (4721,301), (28028,1787), (60777,3875), (88805,5662), (2724927,173735)],[(2,1), (3278,209), (1215242,77481)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed246v0 : AllGood 246 88805 5662 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed246v1 : AllGood 246 88805 5662 (3278,209) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed246v2 : AllGood 246 88805 5662 (1215242,77481) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done246 : IsSquare 246 ∨ NoPoint 246 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack246 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (3278,209), (1215242,77481)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed246v0
  · exact seed246v1
  · exact seed246v2)


private def pack247 : Packet := ⟨85292,5427,[(16,1), (47,3), (63,4), (110,7), (1053,67), (1163,74), (11520,733), (12683,807), (24203,1540), (61089,3887), (85292,5427), (2619849,166697)],[(2,1), (93,6), (990,63), (10467,666), (110658,7041), (1169885,74438)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v0 : AllGood 247 85292 5427 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v1 : AllGood 247 85292 5427 (93,6) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v2 : AllGood 247 85292 5427 (990,63) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v3 : AllGood 247 85292 5427 (10467,666) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v4 : AllGood 247 85292 5427 (110658,7041) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v5 : AllGood 247 85292 5427 (1169885,74438) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done247 : IsSquare 247 ∨ NoPoint 247 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack247 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (93,6), (990,63), (10467,666), (110658,7041), (1169885,74438)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed247v0
  · exact seed247v1
  · exact seed247v2
  · exact seed247v3
  · exact seed247v4
  · exact seed247v5)


private def pack248 : Packet := ⟨63,4,[(16,1), (47,3), (63,4), (1937,123)],[(2,1), (866,55)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed248v0 : AllGood 248 63 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=44) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed248v1 : AllGood 248 63 4 (866,55) := by
  apply block_cover (width:=48) (blocks:=44) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done248 : IsSquare 248 ∨ NoPoint 248 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack248 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (866,55)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed248v0
  · exact seed248v1)


private def pack249 : Packet := ⟨8553815,542076,[(16,1), (63,4), (79,5), (142,9), (789,50), (931,59), (3582,227), (36751,2329), (113835,7214), (150586,9543), (866765,54929), (1017351,64472), (1884116,119401), (6669699,422675), (8553815,542076), (263284149,16684955)],[(2,1), (994,63), (7306,463), (143422,9089), (1054102,66801), (117869294,7469663)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v0 : AllGood 249 8553815 542076 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v1 : AllGood 249 8553815 542076 (994,63) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v2 : AllGood 249 8553815 542076 (7306,463) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v3 : AllGood 249 8553815 542076 (143422,9089) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v4 : AllGood 249 8553815 542076 (1054102,66801) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v5 : AllGood 249 8553815 542076 (117869294,7469663) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done249 : IsSquare 249 ∨ NoPoint 249 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack249 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (994,63), (7306,463), (143422,9089), (1054102,66801), (117869294,7469663)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed249v0
  · exact seed249v1
  · exact seed249v2
  · exact seed249v3
  · exact seed249v4
  · exact seed249v5)


private def pack250 : Packet := ⟨39480499,2496966,[(16,1), (79,5), (253,16), (838,53), (3605,228), (4443,281), (136895,8658), (141338,8939), (702247,44414), (2248079,142181), (7446484,470957), (32034015,2026009), (39480499,2496966), (1216448985,76934989)],[(2,1), (1502,95), (3233002,204473), (545280502,34486567)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed250v0 : AllGood 250 39480499 2496966 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed250v1 : AllGood 250 39480499 2496966 (1502,95) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed250v2 : AllGood 250 39480499 2496966 (3233002,204473) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed250v3 : AllGood 250 39480499 2496966 (545280502,34486567) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done250 : IsSquare 250 ∨ NoPoint 250 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack250 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1502,95), (3233002,204473), (545280502,34486567)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed250v0
  · exact seed250v1
  · exact seed250v2
  · exact seed250v3)


private def pack251 : Packet := ⟨3674890,231957,[(16,1), (95,6), (206,13), (301,19), (808,51), (1917,121), (29563,1866), (61043,3853), (151649,9572), (212692,13425), (577033,36422), (3097857,195535), (3674890,231957), (113344557,7154245)],[(2,1), (253,16), (1792142,113119), (50871427,3210976)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed251v0 : AllGood 251 3674890 231957 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed251v1 : AllGood 251 3674890 231957 (253,16) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed251v2 : AllGood 251 3674890 231957 (1792142,113119) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed251v3 : AllGood 251 3674890 231957 (50871427,3210976) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done251 : IsSquare 251 ∨ NoPoint 251 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack251 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (253,16), (1792142,113119), (50871427,3210976)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed251v0
  · exact seed251v1
  · exact seed251v2
  · exact seed251v3)


private def pack252 : Packet := ⟨127,8,[(16,1), (111,7), (127,8), (3921,247)],[(2,1), (110,7), (142,9), (1762,111)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed252v0 : AllGood 252 127 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed252v1 : AllGood 252 127 8 (110,7) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed252v2 : AllGood 252 127 8 (142,9) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed252v3 : AllGood 252 127 8 (1762,111) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done252 : IsSquare 252 ∨ NoPoint 252 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack252 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (110,7), (142,9), (1762,111)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed252v0
  · exact seed252v1
  · exact seed252v2
  · exact seed252v3)


private def pack253 : Packet := ⟨3222617399,202604220,[(16,1), (159,10), (175,11), (334,21), (509,32), (1352,85), (1861,117), (14379,904), (59377,3733), (133133,8370), (325643,20473), (784419,49316), (3463319,217737), (25027652,1573475), (28490971,1791212), (82009594,5155899), (110500565,6947111), (192510159,12103010), (303010724,19050121), (2919606675,183554099), (3222617399,202604220), (99598128645,6261680699)],[(2,1), (3038,191), (132064898,8302849), (44813632862,2817408959)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed253v0 : AllGood 253 3222617399 202604220 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed253v1 : AllGood 253 3222617399 202604220 (3038,191) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed253v2 : AllGood 253 3222617399 202604220 (132064898,8302849) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed253v3 : AllGood 253 3222617399 202604220 (44813632862,2817408959) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done253 : IsSquare 253 ∨ NoPoint 253 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack253 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (3038,191), (132064898,8302849), (44813632862,2817408959)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed253v0
  · exact seed253v1
  · exact seed253v2
  · exact seed253v3)


private def pack254 : Packet := ⟨255,16,[(16,1), (239,15), (255,16), (7889,495)],[(2,1), (3554,223)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed254v0 : AllGood 254 255 16 (2,1) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed254v1 : AllGood 254 255 16 (3554,223) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done254 : IsSquare 254 ∨ NoPoint 254 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack254 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (3554,223)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed254v0
  · exact seed254v1)


private def pack255 : Packet := ⟨16,1,[(16,1), (495,31)],[(2,1), (223,14)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed255v0 : AllGood 255 16 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=70) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed255v1 : AllGood 255 16 1 (223,14) := by
  apply block_cover (width:=48) (blocks:=70) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done255 : IsSquare 255 ∨ NoPoint 255 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack255 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (223,14)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed255v0
  · exact seed255v1)


theorem checked245 (k : ℕ) (lo : 245≤k) (hi : k<256) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done245
  · exact done246
  · exact done247
  · exact done248
  · exact done249
  · exact done250
  · exact done251
  · exact done252
  · exact done253
  · exact done254
  · exact done255

#print axioms checked245

end OrdowskiExternalMid.OrdowskiMixed
