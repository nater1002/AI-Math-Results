import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack146 : Packet := ⟨145,12,[(145,12), (3492,289)],[(2,1), (1462,121)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed146v0 : AllGood 146 145 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed146v1 : AllGood 146 145 12 (1462,121) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done146 : IsSquare 146 ∨ NoPoint 146 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack146 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1462,121)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed146v0
  · exact seed146v1)


private def pack147 : Packet := ⟨97,8,[(97,8), (2340,193)],[(2,1), (47,4), (145,12), (982,81)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v0 : AllGood 147 97 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v1 : AllGood 147 97 8 (47,4) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v2 : AllGood 147 97 8 (145,12) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v3 : AllGood 147 97 8 (982,81) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done147 : IsSquare 147 ∨ NoPoint 147 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack147 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (47,4), (145,12), (982,81)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed147v0
  · exact seed147v1
  · exact seed147v2
  · exact seed147v3)


private def pack148 : Packet := ⟨73,6,[(73,6), (1764,145)],[(2,1), (72,6), (742,61)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v0 : AllGood 148 73 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v1 : AllGood 148 73 6 (72,6) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v2 : AllGood 148 73 6 (742,61) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done148 : IsSquare 148 ∨ NoPoint 148 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack148 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (72,6), (742,61)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed148v0
  · exact seed148v1
  · exact seed148v2)


private def pack149 : Packet := ⟨25801741449,2113761020,[(49,4), (61,5), (354,29), (1123,92), (3723,305), (19738,1617), (23461,1922), (113582,9305), (2749429,225242), (11111298,910273), (13860727,1135515), (80414933,6587848), (255105526,20899059), (845731511,69285025), (4483763081,367324184), (5329494592,436609209), (25801741449,2113761020), (624571289368,51166873689)],[(2,1), (598,49), (3127820518,256241041), (263346909082,21574219409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v0 : AllGood 149 25801741449 2113761020 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v1 : AllGood 149 25801741449 2113761020 (598,49) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v2 : AllGood 149 25801741449 2113761020 (3127820518,256241041) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v3 : AllGood 149 25801741449 2113761020 (263346909082,21574219409) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done149 : IsSquare 149 ∨ NoPoint 149 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack149 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (598,49), (3127820518,256241041), (263346909082,21574219409)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed149v0
  · exact seed149v1
  · exact seed149v2
  · exact seed149v3)


private def pack150 : Packet := ⟨49,4,[(49,4), (1188,97)],[(2,1), (502,41)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed150v0 : AllGood 150 49 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed150v1 : AllGood 150 49 4 (502,41) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done150 : IsSquare 150 ∨ NoPoint 150 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack150 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (502,41)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed150v0
  · exact seed150v1)


private def pack151 : Packet := ⟨1728148040,140634693,[(37,3), (86,7), (639,52), (725,59), (2814,229), (11981,975), (14795,1204), (26776,2179), (41571,3383), (484057,39392), (525628,42775), (1009685,82167), (1535313,124942), (7150937,581935), (22988124,1870747), (30139061,2452682), (233961551,19039521), (498062163,40531724), (1728148040,140634693), (41973615123,3415764356)],[(2,1), (602,49), (50738,4129), (2503427,203726), (210973427,17168774), (17779542563,1446878654)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v0 : AllGood 151 1728148040 140634693 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v1 : AllGood 151 1728148040 140634693 (602,49) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v2 : AllGood 151 1728148040 140634693 (50738,4129) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v3 : AllGood 151 1728148040 140634693 (2503427,203726) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v4 : AllGood 151 1728148040 140634693 (210973427,17168774) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v5 : AllGood 151 1728148040 140634693 (17779542563,1446878654) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done151 : IsSquare 151 ∨ NoPoint 151 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack151 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (602,49), (50738,4129), (2503427,203726), (210973427,17168774), (17779542563,1446878654)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed151v0
  · exact seed151v1
  · exact seed151v2
  · exact seed151v3
  · exact seed151v4
  · exact seed151v5)


private def pack152 : Packet := ⟨37,3,[(37,3), (900,73)],[(2,1), (382,31)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed152v0 : AllGood 152 37 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed152v1 : AllGood 152 37 3 (382,31) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done152 : IsSquare 152 ∨ NoPoint 152 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack152 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (382,31)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed152v0
  · exact seed152v1)


private def pack153 : Packet := ⟨2177,176,[(25,2), (37,3), (99,8), (235,19), (569,46), (804,65), (2177,176), (53052,4289)],[(2,1), (22574,1825)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed153v0 : AllGood 153 2177 176 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed153v1 : AllGood 153 2177 176 (22574,1825) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done153 : IsSquare 153 ∨ NoPoint 153 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack153 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (22574,1825)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed153v0
  · exact seed153v1)


private def pack154 : Packet := ⟨21295,1716,[(25,2), (62,5), (211,17), (273,22), (757,61), (1030,83), (3847,310), (8724,703), (21295,1716), (519804,41887)],[(2,1), (86,7), (310,25), (5150,415), (18478,1489), (221674,17863)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v0 : AllGood 154 21295 1716 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v1 : AllGood 154 21295 1716 (86,7) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v2 : AllGood 154 21295 1716 (310,25) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v3 : AllGood 154 21295 1716 (5150,415) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v4 : AllGood 154 21295 1716 (18478,1489) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v5 : AllGood 154 21295 1716 (221674,17863) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done154 : IsSquare 154 ∨ NoPoint 154 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack154 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (86,7), (310,25), (5150,415), (18478,1489), (221674,17863)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed154v0
  · exact seed154v1
  · exact seed154v2
  · exact seed154v3
  · exact seed154v4
  · exact seed154v5)


private def pack155 : Packet := ⟨249,20,[(25,2), (112,9), (249,20), (6088,489)],[(2,1), (2602,209)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed155v0 : AllGood 155 249 20 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed155v1 : AllGood 155 249 20 (2602,209) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done155 : IsSquare 155 ∨ NoPoint 155 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack155 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2602,209)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed155v0
  · exact seed155v1)


private def pack156 : Packet := ⟨25,2,[(25,2), (612,49)],[(2,1), (262,21)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed156v0 : AllGood 156 25 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed156v1 : AllGood 156 25 2 (262,21) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done156 : IsSquare 156 ∨ NoPoint 156 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack156 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (262,21)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed156v0
  · exact seed156v1)


private def pack157 : Packet := ⟨46698728731849,3726964292220,[(13,1), (25,2), (188,15), (213,17), (1253,100), (2719,217), (3972,317), (6691,534), (10663,851), (17354,1385), (45371,3621), (244209,19490), (289580,23111), (2271269,181267), (2560849,204378), (4832118,385645), (118531681,9459858), (123363799,9845503), (241895480,19305361), (1816632159,144983030), (2058527639,164288391), (12109270354,966424985), (26277068347,2097138361), (38386338701,3063563346), (64663407048,5160701707), (103049745749,8224265053), (167713152797,13384966760), (438476051343,34994198573), (2360093409512,188355959625), (2798569460855,223350158198), (21950079635497,1751807067011), (24748649096352,1975157225209), (46698728731849,3726964292220), (1145518138660728,91422300238489)],[(2,1), (4398,351), (3673798,293201), (972414038,77607089), (812288695638,64827695439), (491735936414842,39244800147409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v0 : AllGood 157 46698728731849 3726964292220 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v1 : AllGood 157 46698728731849 3726964292220 (4398,351) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v2 : AllGood 157 46698728731849 3726964292220 (3673798,293201) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v3 : AllGood 157 46698728731849 3726964292220 (972414038,77607089) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v4 : AllGood 157 46698728731849 3726964292220 (812288695638,64827695439) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v5 : AllGood 157 46698728731849 3726964292220 (491735936414842,39244800147409) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done157 : IsSquare 157 ∨ NoPoint 157 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack157 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (4398,351), (3673798,293201), (972414038,77607089), (812288695638,64827695439), (491735936414842,39244800147409)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed157v0
  · exact seed157v1
  · exact seed157v2
  · exact seed157v3
  · exact seed157v4
  · exact seed157v5)


theorem checked146 (k : ℕ) (lo : 146≤k) (hi : k<158) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done146
  · exact done147
  · exact done148
  · exact done149
  · exact done150
  · exact done151
  · exact done152
  · exact done153
  · exact done154
  · exact done155
  · exact done156
  · exact done157


#print axioms checked146
end Ordowski224.R3Ext.OrdowskiThree
