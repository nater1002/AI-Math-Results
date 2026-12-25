import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack233 : Packet := ⟨1072400673,70255304,[(46,3), (61,4), (229,15), (290,19), (519,34), (809,53), (1328,87), (4793,314), (6121,401), (23156,1517), (700801,45911), (2125559,139250), (2826360,185161), (10604639,694733), (13430999,879894), (24035638,1574627), (37466637,2454521), (61502275,4029148), (221973462,14541965), (283475737,18571113), (1072400673,70255304), (32455495927,2126230233)],[(2,1), (14224684486,931890065)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed233v0 : AllGood 233 1072400673 70255304 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed233v1 : AllGood 233 1072400673 70255304 (14224684486,931890065) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done233 : IsSquare 233 ∨ NoPoint 233 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack233 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (14224684486,931890065)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed233v0
  · exact seed233v1)


private def pack234 : Packet := ⟨5201,340,[(46,3), (107,7), (153,10), (413,27), (566,37), (1545,101), (5201,340), (157575,10301)],[(2,1), (106,7), (5614,367), (69158,4521)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed234v0 : AllGood 234 5201 340 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed234v1 : AllGood 234 5201 340 (106,7) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed234v2 : AllGood 234 5201 340 (5614,367) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed234v3 : AllGood 234 5201 340 (69158,4521) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done234 : IsSquare 234 ∨ NoPoint 234 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack234 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (106,7), (5614,367), (69158,4521)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed234v0
  · exact seed234v1
  · exact seed234v2
  · exact seed234v3)


private def pack235 : Packet := ⟨46,3,[(46,3), (1395,91)],[(2,1), (613,40)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed235v0 : AllGood 235 46 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=45) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed235v1 : AllGood 235 46 3 (613,40) := by
  apply block_cover (width:=48) (blocks:=45) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done235 : IsSquare 235 ∨ NoPoint 235 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack235 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (613,40)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed235v0
  · exact seed235v1)


private def pack236 : Packet := ⟨561799,36570,[(31,2), (46,3), (169,11), (891,58), (1060,69), (7251,472), (8311,541), (48806,3177), (154729,10072), (203535,13249), (561799,36570), (17057505,1110349)],[(2,1), (7082,461), (9202,599), (7506922,488659)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed236v0 : AllGood 236 561799 36570 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed236v1 : AllGood 236 561799 36570 (7082,461) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed236v2 : AllGood 236 561799 36570 (9202,599) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed236v3 : AllGood 236 561799 36570 (7506922,488659) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done236 : IsSquare 236 ∨ NoPoint 236 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack236 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (7082,461), (9202,599), (7506922,488659)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed236v0
  · exact seed236v1
  · exact seed236v2
  · exact seed236v3)


private def pack237 : Packet := ⟨228151,14820,[(31,2), (46,3), (77,5), (585,38), (5927,385), (42074,2733), (48001,3118), (90075,5851), (228151,14820), (6934605,450451)],[(2,1), (3056038,198511)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed237v0 : AllGood 237 228151 14820 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed237v1 : AllGood 237 228151 14820 (3056038,198511) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done237 : IsSquare 237 ∨ NoPoint 237 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack237 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (3056038,198511)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed237v0
  · exact seed237v1)


private def pack238 : Packet := ⟨11663,756,[(31,2), (77,5), (108,7), (1589,103), (1697,110), (4983,323), (11663,756), (354873,23003)],[(2,1), (138,9), (478,31), (2854,185), (9858,639), (156602,10151)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v0 : AllGood 238 11663 756 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v1 : AllGood 238 11663 756 (138,9) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v2 : AllGood 238 11663 756 (478,31) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v3 : AllGood 238 11663 756 (2854,185) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v4 : AllGood 238 11663 756 (9858,639) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v5 : AllGood 238 11663 756 (156602,10151) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done238 : IsSquare 238 ∨ NoPoint 238 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack238 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (138,9), (478,31), (2854,185), (9858,639), (156602,10151)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed238v0
  · exact seed238v1
  · exact seed238v2
  · exact seed238v3
  · exact seed238v4
  · exact seed238v5)


private def pack239 : Packet := ⟨6195120,400729,[(31,2), (170,11), (201,13), (572,37), (2489,161), (37907,2452), (154117,9969), (346141,22390), (500258,32359), (2847431,184185), (6195120,400729), (188701031,12206055)],[(2,1), (6694,433), (108743,7034), (83383991,5393662)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed239v0 : AllGood 239 6195120 400729 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed239v1 : AllGood 239 6195120 400729 (6694,433) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed239v2 : AllGood 239 6195120 400729 (108743,7034) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed239v3 : AllGood 239 6195120 400729 (83383991,5393662) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done239 : IsSquare 239 ∨ NoPoint 239 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack239 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (6694,433), (108743,7034), (83383991,5393662)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed239v0
  · exact seed239v1
  · exact seed239v2
  · exact seed239v3)


private def pack240 : Packet := ⟨31,2,[(31,2), (945,61)],[(2,1), (418,27)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed240v0 : AllGood 240 31 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=49) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed240v1 : AllGood 240 31 2 (418,27) := by
  apply block_cover (width:=48) (blocks:=49) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done240 : IsSquare 240 ∨ NoPoint 240 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack240 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (418,27)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed240v0
  · exact seed240v1)


private def pack241 : Packet := ⟨10085143557001249,649641205044600,[(16,1), (31,2), (295,19), (326,21), (1925,124), (6101,393), (20228,1303), (26329,1696), (46557,2999), (166000,10693), (544557,35078), (2888785,186083), (3433342,221161), (33788863,2176532), (37222205,2397693), (71011068,4574225), (2167554245,139624443), (2238565313,144198668), (4406119558,283823111), (41893641335,2698606667), (46299760893,2982429778), (273392445800,17610755557), (866477098293,55814696449), (2872823740679,185054844904), (3739300838972,240869541353), (6612124579651,425924386257), (23575674577925,1518642700124), (77339148313426,4981852486629), (410271416145055,26427905133269), (487610564458481,31409757619898), (4798766496271384,309115723712351), (5286377060729865,340525481332249), (10085143557001249,649641205044600), (307840683770767335,19829761632670249)],[(2,1), (8678,559), (137714746628578,8870986659391), (136393243301746102,8785861146912049)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed241v0 : AllGood 241 10085143557001249 649641205044600 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed241v1 : AllGood 241 10085143557001249 649641205044600 (8678,559) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed241v2 : AllGood 241 10085143557001249 649641205044600 (137714746628578,8870986659391) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed241v3 : AllGood 241 10085143557001249 649641205044600 (136393243301746102,8785861146912049) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done241 : IsSquare 241 ∨ NoPoint 241 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack241 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (8678,559), (137714746628578,8870986659391), (136393243301746102,8785861146912049)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed241v0
  · exact seed241v1
  · exact seed241v2
  · exact seed241v3)


private def pack242 : Packet := ⟨19601,1260,[(16,1), (31,2), (109,7), (140,9), (2069,133), (2209,142), (8696,559), (10905,701), (19601,1260), (598935,38501)],[(2,1), (482,31), (4838,311), (265718,17081)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed242v0 : AllGood 242 19601 1260 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed242v1 : AllGood 242 19601 1260 (482,31) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed242v2 : AllGood 242 19601 1260 (4838,311) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed242v3 : AllGood 242 19601 1260 (265718,17081) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done242 : IsSquare 242 ∨ NoPoint 242 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack242 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (482,31), (4838,311), (265718,17081)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed242v0
  · exact seed242v1
  · exact seed242v2
  · exact seed242v3)


private def pack243 : Packet := ⟨70226,4505,[(16,1), (31,2), (78,5), (265,17), (4053,260), (12424,797), (28901,1854), (41325,2651), (70226,4505), (2148105,137801)],[(2,1), (954263,61216)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed243v0 : AllGood 243 70226 4505 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed243v1 : AllGood 243 70226 4505 (954263,61216) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done243 : IsSquare 243 ∨ NoPoint 243 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack243 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (954263,61216)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed243v0
  · exact seed243v1)


private def pack244 : Packet := ⟨1766319049,113076990,[(16,1), (31,2), (47,3), (78,5), (125,8), (328,21), (453,29), (2593,166), (3046,195), (5639,361), (53797,3444), (59436,3805), (410413,26274), (469849,30079), (4639054,296985), (5108903,327064), (9747957,624049), (53848688,3447309), (63596645,4071358), (181041978,11590025), (244638623,15661383), (425680601,27251408), (670319224,42912791), (1095999825,70164199), (1766319049,113076990), (54085571295,3462473899)],[(2,1), (124,8), (734,47), (10372,664), (13418,859), (189586,12137), (1118006,71573), (15796558,1011271), (20435612,1308256), (288739354,18484643), (1702722404,109005632), (24058147462,1540165069)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v0 : AllGood 244 1766319049 113076990 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v1 : AllGood 244 1766319049 113076990 (124,8) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v2 : AllGood 244 1766319049 113076990 (734,47) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v3 : AllGood 244 1766319049 113076990 (10372,664) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v4 : AllGood 244 1766319049 113076990 (13418,859) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v5 : AllGood 244 1766319049 113076990 (189586,12137) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v6 : AllGood 244 1766319049 113076990 (1118006,71573) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v7 : AllGood 244 1766319049 113076990 (15796558,1011271) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v8 : AllGood 244 1766319049 113076990 (20435612,1308256) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v9 : AllGood 244 1766319049 113076990 (288739354,18484643) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v10 : AllGood 244 1766319049 113076990 (1702722404,109005632) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v11 : AllGood 244 1766319049 113076990 (24058147462,1540165069) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done244 : IsSquare 244 ∨ NoPoint 244 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack244 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (124,8), (734,47), (10372,664), (13418,859), (189586,12137), (1118006,71573), (15796558,1011271), (20435612,1308256), (288739354,18484643), (1702722404,109005632), (24058147462,1540165069)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed244v0
  · exact seed244v1
  · exact seed244v2
  · exact seed244v3
  · exact seed244v4
  · exact seed244v5
  · exact seed244v6
  · exact seed244v7
  · exact seed244v8
  · exact seed244v9
  · exact seed244v10
  · exact seed244v11)


theorem checked233 (k : ℕ) (lo : 233≤k) (hi : k<245) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done233
  · exact done234
  · exact done235
  · exact done236
  · exact done237
  · exact done238
  · exact done239
  · exact done240
  · exact done241
  · exact done242
  · exact done243
  · exact done244

#print axioms checked233

end OrdowskiExternalMid.OrdowskiMixed
