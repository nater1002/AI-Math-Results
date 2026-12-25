import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack197 : Packet := ⟨393,28,[(393,28), (11018,785)],[(2,1), (4730,337)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed197v0 : AllGood 197 393 28 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed197v1 : AllGood 197 393 28 (4730,337) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done197 : IsSquare 197 ∨ NoPoint 197 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack197 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (4730,337)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed197v0
  · exact seed197v1)


private def pack198 : Packet := ⟨197,14,[(197,14), (5530,393)],[(2,1), (2378,169)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed198v0 : AllGood 198 197 14 (2,1) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed198v1 : AllGood 198 197 14 (2378,169) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done198 : IsSquare 198 ∨ NoPoint 198 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack198 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2378,169)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed198v0
  · exact seed198v1)


private def pack199 : Packet := ⟨16266196520,1153080099,[(127,9), (268,19), (395,28), (1058,75), (2511,178), (13613,965), (56963,4038), (70576,5003), (127539,9041), (1728583,122536), (1856122,131577), (3584705,254113), (16194942,1148029), (84559415,5994258), (185313772,13136545), (455186959,32267348), (640500731,45403893), (1736188421,123075134), (16266196520,1153080099), (457189690981,32409317906)],[(2,1), (197,14), (1594,113), (51941,3682), (30533762,2164481), (994933333,70528954), (8040441374,569971777), (196930546661,13960036322)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v0 : AllGood 199 16266196520 1153080099 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v1 : AllGood 199 16266196520 1153080099 (197,14) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v2 : AllGood 199 16266196520 1153080099 (1594,113) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v3 : AllGood 199 16266196520 1153080099 (51941,3682) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v4 : AllGood 199 16266196520 1153080099 (30533762,2164481) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v5 : AllGood 199 16266196520 1153080099 (994933333,70528954) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v6 : AllGood 199 16266196520 1153080099 (8040441374,569971777) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v7 : AllGood 199 16266196520 1153080099 (196930546661,13960036322) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done199 : IsSquare 199 ∨ NoPoint 199 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack199 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (197,14), (1594,113), (51941,3682), (30533762,2164481), (994933333,70528954), (8040441374,569971777), (196930546661,13960036322)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed199v0
  · exact seed199v1
  · exact seed199v2
  · exact seed199v3
  · exact seed199v4
  · exact seed199v5
  · exact seed199v6
  · exact seed199v7)


private def pack200 : Packet := ⟨99,7,[(99,7), (2786,197)],[(2,1), (98,7), (1202,85)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed200v0 : AllGood 200 99 7 (2,1) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed200v1 : AllGood 200 99 7 (98,7) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed200v2 : AllGood 200 99 7 (1202,85) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done200 : IsSquare 200 ∨ NoPoint 200 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack200 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (98,7), (1202,85)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed200v0
  · exact seed200v1
  · exact seed200v2)


private def pack201 : Packet := ⟨515095,36332,[(71,5), (85,6), (156,11), (241,17), (638,45), (879,62), (7670,541), (8549,603), (24768,1747), (33317,2350), (58085,4097), (91402,6447), (515095,36332), (14514062,1023743)],[(2,1), (6272542,442431)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed201v0 : AllGood 201 515095 36332 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed201v1 : AllGood 201 515095 36332 (6272542,442431) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done201 : IsSquare 201 ∨ NoPoint 201 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack201 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (6272542,442431)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed201v0
  · exact seed201v1)


private def pack202 : Packet := ⟨19731763,1388322,[(57,4), (71,5), (199,14), (469,33), (668,47), (3141,221), (88616,6235), (357605,25161), (446221,31396), (1250047,87953), (2946315,207302), (4196362,295255), (19731763,1388322), (556685726,39168271)],[(2,1), (810,57), (18178,1279), (107462,7561), (2411478,169671), (240977518,16955119)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v0 : AllGood 202 19731763 1388322 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v1 : AllGood 202 19731763 1388322 (810,57) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v2 : AllGood 202 19731763 1388322 (18178,1279) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v3 : AllGood 202 19731763 1388322 (107462,7561) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v4 : AllGood 202 19731763 1388322 (2411478,169671) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v5 : AllGood 202 19731763 1388322 (240977518,16955119) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done202 : IsSquare 202 ∨ NoPoint 202 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack202 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (810,57), (18178,1279), (107462,7561), (2411478,169671), (240977518,16955119)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed202v0
  · exact seed202v1
  · exact seed202v2
  · exact seed202v3
  · exact seed202v4
  · exact seed202v5)


private def pack203 : Packet := ⟨57,4,[(57,4), (1610,113)],[(2,1), (698,49)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed203v0 : AllGood 203 57 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed203v1 : AllGood 203 57 4 (698,49) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done203 : IsSquare 203 ∨ NoPoint 203 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack203 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (698,49)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed203v0
  · exact seed203v1)


private def pack204 : Packet := ⟨4999,350,[(43,3), (57,4), (100,7), (657,46), (757,53), (1414,99), (4999,350), (141386,9899)],[(2,1), (70,5), (614,43), (814,57), (7070,495), (61402,4299)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v0 : AllGood 204 4999 350 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v1 : AllGood 204 4999 350 (70,5) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v2 : AllGood 204 4999 350 (614,43) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v3 : AllGood 204 4999 350 (814,57) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v4 : AllGood 204 4999 350 (7070,495) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v5 : AllGood 204 4999 350 (61402,4299) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done204 : IsSquare 204 ∨ NoPoint 204 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack204 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (70,5), (614,43), (814,57), (7070,495), (61402,4299)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed204v0
  · exact seed204v1
  · exact seed204v2
  · exact seed204v3
  · exact seed204v4
  · exact seed204v5)


private def pack205 : Packet := ⟨39689,2772,[(43,3), (272,19), (315,22), (1532,107), (1847,129), (12614,881), (39689,2772), (1123906,78497)],[(2,1), (488882,34145)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed205v0 : AllGood 205 39689 2772 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed205v1 : AllGood 205 39689 2772 (488882,34145) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done205 : IsSquare 205 ∨ NoPoint 205 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack205 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (488882,34145)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed205v0
  · exact seed205v1)


private def pack206 : Packet := ⟨59535,4148,[(29,2), (43,3), (244,17), (3459,241), (17539,1222), (20998,1463), (59535,4148), (1687978,117607)],[(2,1), (735418,51239)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed206v0 : AllGood 206 59535 4148 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed206v1 : AllGood 206 59535 4148 (735418,51239) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v1 : AllGood 207 1151 80 (25,2) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v2 : AllGood 207 1151 80 (4345,302) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v3 : AllGood 207 1151 80 (14258,991) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v1 : AllGood 208 649 45 (158,11) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v2 : AllGood 208 649 45 (418,29) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v3 : AllGood 208 649 45 (8062,559) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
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


theorem checked197 (k : ℕ) (lo : 197≤k) (hi : k<209) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done197
  · exact done198
  · exact done199
  · exact done200
  · exact done201
  · exact done202
  · exact done203
  · exact done204
  · exact done205
  · exact done206
  · exact done207
  · exact done208

#print axioms checked197

end OrdowskiExternalMid.OrdowskiMixed
