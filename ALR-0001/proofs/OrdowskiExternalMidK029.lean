import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack29 : Packet := ⟨9801,1820,[(11,2), (16,3), (27,5), (70,13), (727,135), (1524,283), (2251,418), (3775,701), (9801,1820), (101785,18901)],[(2,1), (350,65), (33178,6161)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v0 : AllGood 29 9801 1820 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v1 : AllGood 29 9801 1820 (350,65) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v2 : AllGood 29 9801 1820 (33178,6161) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done29 : IsSquare 29 ∨ NoPoint 29 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack29 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (350,65), (33178,6161)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed29v0
  · exact seed29v1
  · exact seed29v2)


private def pack30 : Packet := ⟨11,2,[(11,2), (115,21)],[(2,1), (38,7)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed30v0 : AllGood 30 11 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed30v1 : AllGood 30 11 2 (38,7) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done30 : IsSquare 30 ∨ NoPoint 30 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack30 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (38,7)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed30v0
  · exact seed30v1)


private def pack31 : Packet := ⟨1520,273,[(6,1), (11,2), (39,7), (206,37), (657,118), (863,155), (1520,273), (16063,2885)],[(2,1), (33,6), (618,111), (5423,974)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v0 : AllGood 31 1520 273 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v1 : AllGood 31 1520 273 (33,6) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v2 : AllGood 31 1520 273 (618,111) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v3 : AllGood 31 1520 273 (5423,974) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done31 : IsSquare 31 ∨ NoPoint 31 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack31 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (33,6), (618,111), (5423,974)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed31v0
  · exact seed31v1
  · exact seed31v2
  · exact seed31v3)


private def pack32 : Packet := ⟨17,3,[(6,1), (11,2), (17,3), (181,32)],[(2,1), (10,2), (22,4), (62,11)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v0 : AllGood 32 17 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v1 : AllGood 32 17 3 (10,2) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v2 : AllGood 32 17 3 (22,4) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v3 : AllGood 32 17 3 (62,11) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done32 : IsSquare 32 ∨ NoPoint 32 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack32 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (10,2), (22,4), (62,11)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed32v0
  · exact seed32v1
  · exact seed32v2
  · exact seed32v3)


private def pack33 : Packet := ⟨23,4,[(6,1), (17,3), (23,4), (247,43)],[(2,1), (86,15)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed33v0 : AllGood 33 23 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed33v1 : AllGood 33 23 4 (86,15) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done33 : IsSquare 33 ∨ NoPoint 33 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack33 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (86,15)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed33v0
  · exact seed33v1)


private def pack34 : Packet := ⟨35,6,[(6,1), (29,5), (35,6), (379,65)],[(2,1), (134,23)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed34v0 : AllGood 34 35 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed34v1 : AllGood 34 35 6 (134,23) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done34 : IsSquare 34 ∨ NoPoint 34 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack34 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (134,23)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed34v0
  · exact seed34v1)


private def pack35 : Packet := ⟨6,1,[(6,1), (65,11)],[(2,1), (23,4)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed35v0 : AllGood 35 6 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed35v1 : AllGood 35 6 1 (23,4) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done35 : IsSquare 35 ∨ NoPoint 35 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack35 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (23,4)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed35v0
  · exact seed35v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done36 : IsSquare 36 ∨ NoPoint 36 := Or.inl ⟨6,by decide⟩


private def pack37 : Packet := ⟨73,12,[(73,12), (882,145)],[(2,1), (298,49)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed37v0 : AllGood 37 73 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed37v1 : AllGood 37 73 12 (298,49) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done37 : IsSquare 37 ∨ NoPoint 37 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack37 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (298,49)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed37v0
  · exact seed37v1)


private def pack38 : Packet := ⟨37,6,[(37,6), (450,73)],[(2,1), (154,25)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed38v0 : AllGood 38 37 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed38v1 : AllGood 38 37 6 (154,25) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done38 : IsSquare 38 ∨ NoPoint 38 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack38 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (154,25)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed38v0
  · exact seed38v1)


private def pack39 : Packet := ⟨25,4,[(25,4), (306,49)],[(2,1), (11,2), (37,6), (106,17)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v0 : AllGood 39 25 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v1 : AllGood 39 25 4 (11,2) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v2 : AllGood 39 25 4 (37,6) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v3 : AllGood 39 25 4 (106,17) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done39 : IsSquare 39 ∨ NoPoint 39 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack39 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (11,2), (37,6), (106,17)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed39v0
  · exact seed39v1
  · exact seed39v2
  · exact seed39v3)


private def pack40 : Packet := ⟨19,3,[(19,3), (234,37)],[(2,1), (18,3), (82,13)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed40v0 : AllGood 40 19 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed40v1 : AllGood 40 19 3 (18,3) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed40v2 : AllGood 40 19 3 (82,13) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done40 : IsSquare 40 ∨ NoPoint 40 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack40 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (18,3), (82,13)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed40v0
  · exact seed40v1
  · exact seed40v2)


theorem checked29 (k : ℕ) (lo : 29≤k) (hi : k<41) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done29
  · exact done30
  · exact done31
  · exact done32
  · exact done33
  · exact done34
  · exact done35
  · exact done36
  · exact done37
  · exact done38
  · exact done39
  · exact done40

#print axioms checked29

end OrdowskiExternalMid.OrdowskiMixed
