import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack221 : Packet := ⟨1665,112,[(15,1), (104,7), (223,15), (1442,97), (1665,112), (48062,3233)],[(2,1), (21422,1441)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed221v0 : AllGood 221 1665 112 (2,1) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed221v1 : AllGood 221 1665 112 (21422,1441) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done221 : IsSquare 221 ∨ NoPoint 221 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack221 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (21422,1441)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed221v0
  · exact seed221v1)


private def pack222 : Packet := ⟨149,10,[(15,1), (134,9), (149,10), (4306,289)],[(2,1), (1922,129)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed222v0 : AllGood 222 149 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed222v1 : AllGood 222 149 10 (1922,129) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done222 : IsSquare 222 ∨ NoPoint 222 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack222 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1922,129)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed222v0
  · exact seed222v1)


private def pack223 : Packet := ⟨224,15,[(15,1), (209,14), (224,15), (6481,434)],[(2,1), (2897,194)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed223v0 : AllGood 223 224 15 (2,1) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed223v1 : AllGood 223 224 15 (2897,194) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done223 : IsSquare 223 ∨ NoPoint 223 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack223 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2897,194)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed223v0
  · exact seed223v1)


private def pack224 : Packet := ⟨15,1,[(15,1), (434,29)],[(2,1), (26,2), (58,4), (194,13)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed224v0 : AllGood 224 15 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=56) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed224v1 : AllGood 224 15 1 (26,2) := by
  apply block_cover (width:=48) (blocks:=56) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed224v2 : AllGood 224 15 1 (58,4) := by
  apply block_cover (width:=48) (blocks:=56) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed224v3 : AllGood 224 15 1 (194,13) := by
  apply block_cover (width:=48) (blocks:=56) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done224 : IsSquare 224 ∨ NoPoint 224 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack224 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (26,2), (58,4), (194,13)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed224v0
  · exact seed224v1
  · exact seed224v2
  · exact seed224v3)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done225 : IsSquare 225 ∨ NoPoint 225 := Or.inl ⟨15,by decide⟩


private def pack226 : Packet := ⟨451,30,[(451,30), (13545,901)],[(2,1), (5878,391)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed226v0 : AllGood 226 451 30 (2,1) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed226v1 : AllGood 226 451 30 (5878,391) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done226 : IsSquare 226 ∨ NoPoint 226 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack226 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (5878,391)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed226v0
  · exact seed226v1)


private def pack227 : Packet := ⟨226,15,[(226,15), (6795,451)],[(2,1), (2953,196)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed227v0 : AllGood 227 226 15 (2,1) := by
  apply block_cover (width:=48) (blocks:=33) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed227v1 : AllGood 227 226 15 (2953,196) := by
  apply block_cover (width:=48) (blocks:=33) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done227 : IsSquare 227 ∨ NoPoint 227 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack227 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2953,196)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed227v0
  · exact seed227v1)


private def pack228 : Packet := ⟨151,10,[(151,10), (4545,301)],[(2,1), (74,5), (226,15), (1978,131)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed228v0 : AllGood 228 151 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed228v1 : AllGood 228 151 10 (74,5) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed228v2 : AllGood 228 151 10 (226,15) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed228v3 : AllGood 228 151 10 (1978,131) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done228 : IsSquare 228 ∨ NoPoint 228 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack228 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (74,5), (226,15), (1978,131)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed228v0
  · exact seed228v1
  · exact seed228v2
  · exact seed228v3)


private def pack229 : Packet := ⟨5848201,386460,[(106,7), (121,8), (227,15), (1710,113), (51527,3405), (362399,23948), (413926,27353), (776325,51301), (5848201,386460), (176222355,11645101)],[(2,1), (25650,1695), (76802938,5075281)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed229v0 : AllGood 229 5848201 386460 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed229v1 : AllGood 229 5848201 386460 (25650,1695) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed229v2 : AllGood 229 5848201 386460 (76802938,5075281) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done229 : IsSquare 229 ∨ NoPoint 229 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack229 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (25650,1695), (76802938,5075281)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed229v0
  · exact seed229v1
  · exact seed229v2)


private def pack230 : Packet := ⟨91,6,[(91,6), (2745,181)],[(2,1), (1198,79)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed230v0 : AllGood 230 91 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=39) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed230v1 : AllGood 230 91 6 (1198,79) := by
  apply block_cover (width:=48) (blocks:=39) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done230 : IsSquare 230 ∨ NoPoint 230 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack230 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1198,79)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed230v0
  · exact seed230v1)


private def pack231 : Packet := ⟨76,5,[(76,5), (2295,151)],[(2,1), (1003,66)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed231v0 : AllGood 231 76 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed231v1 : AllGood 231 76 5 (1003,66) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done231 : IsSquare 231 ∨ NoPoint 231 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack231 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1003,66)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed231v0
  · exact seed231v1)


private def pack232 : Packet := ⟨19603,1287,[(61,4), (198,13), (1447,95), (4539,298), (19603,1287), (592629,38908)],[(2,1), (350,23), (6382,419), (259378,17029)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed232v0 : AllGood 232 19603 1287 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed232v1 : AllGood 232 19603 1287 (350,23) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed232v2 : AllGood 232 19603 1287 (6382,419) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed232v3 : AllGood 232 19603 1287 (259378,17029) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done232 : IsSquare 232 ∨ NoPoint 232 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack232 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (350,23), (6382,419), (259378,17029)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed232v0
  · exact seed232v1
  · exact seed232v2
  · exact seed232v3)


theorem checked221 (k : ℕ) (lo : 221≤k) (hi : k<233) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done221
  · exact done222
  · exact done223
  · exact done224
  · exact done225
  · exact done226
  · exact done227
  · exact done228
  · exact done229
  · exact done230
  · exact done231
  · exact done232

#print axioms checked221

end OrdowskiExternalMid.OrdowskiMixed
