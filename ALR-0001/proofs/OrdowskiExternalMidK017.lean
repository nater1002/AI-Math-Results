import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack17 : Packet := ⟨33,8,[(33,8), (268,65)],[(2,1), (70,17)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed17v0 : AllGood 17 33 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed17v1 : AllGood 17 33 8 (70,17) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done17 : IsSquare 17 ∨ NoPoint 17 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack17 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (70,17)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed17v0
  · exact seed17v1)


private def pack18 : Packet := ⟨17,4,[(17,4), (140,33)],[(2,1), (38,9)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed18v0 : AllGood 18 17 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed18v1 : AllGood 18 17 4 (38,9) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done18 : IsSquare 18 ∨ NoPoint 18 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack18 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (38,9)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed18v0
  · exact seed18v1)


private def pack19 : Packet := ⟨170,39,[(9,2), (13,3), (48,11), (61,14), (170,39), (1421,326)],[(2,1), (17,4), (74,17), (401,92)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed19v0 : AllGood 19 170 39 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed19v1 : AllGood 19 170 39 (17,4) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed19v2 : AllGood 19 170 39 (74,17) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed19v3 : AllGood 19 170 39 (401,92) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done19 : IsSquare 19 ∨ NoPoint 19 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack19 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (17,4), (74,17), (401,92)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed19v0
  · exact seed19v1
  · exact seed19v2
  · exact seed19v3)


private def pack20 : Packet := ⟨9,2,[(9,2), (76,17)],[(2,1), (8,2), (22,5)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed20v0 : AllGood 20 9 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed20v1 : AllGood 20 9 2 (8,2) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed20v2 : AllGood 20 9 2 (22,5) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done20 : IsSquare 20 ∨ NoPoint 20 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack20 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (8,2), (22,5)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed20v0
  · exact seed20v1
  · exact seed20v2)


private def pack21 : Packet := ⟨55,12,[(5,1), (9,2), (23,5), (32,7), (55,12), (472,103)],[(2,1), (142,31)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed21v0 : AllGood 21 55 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed21v1 : AllGood 21 55 12 (142,31) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done21 : IsSquare 21 ∨ NoPoint 21 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack21 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (142,31)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed21v0
  · exact seed21v1)


private def pack22 : Packet := ⟨197,42,[(5,1), (14,3), (61,13), (136,29), (197,42), (1712,365)],[(2,1), (42,9), (530,113)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed22v0 : AllGood 22 197 42 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed22v1 : AllGood 22 197 42 (42,9) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed22v2 : AllGood 22 197 42 (530,113) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done22 : IsSquare 22 ∨ NoPoint 22 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack22 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (42,9), (530,113)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed22v0
  · exact seed22v1
  · exact seed22v2)


private def pack23 : Packet := ⟨24,5,[(5,1), (19,4), (24,5), (211,44)],[(2,1), (67,14)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed23v0 : AllGood 23 24 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed23v1 : AllGood 23 24 5 (67,14) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done23 : IsSquare 23 ∨ NoPoint 23 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack23 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (67,14)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed23v0
  · exact seed23v1)


private def pack24 : Packet := ⟨5,1,[(5,1), (44,9)],[(2,1), (14,3)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed24v0 : AllGood 24 5 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed24v1 : AllGood 24 5 1 (14,3) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done24 : IsSquare 24 ∨ NoPoint 24 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack24 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (14,3)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed24v0
  · exact seed24v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done25 : IsSquare 25 ∨ NoPoint 25 := Or.inl ⟨5,by decide⟩


private def pack26 : Packet := ⟨51,10,[(51,10), (515,101)],[(2,1), (158,31)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed26v0 : AllGood 26 51 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed26v1 : AllGood 26 51 10 (158,31) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done26 : IsSquare 26 ∨ NoPoint 26 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack26 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (158,31)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed26v0
  · exact seed26v1)


private def pack27 : Packet := ⟨26,5,[(26,5), (265,51)],[(2,1), (83,16)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed27v0 : AllGood 27 26 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed27v1 : AllGood 27 26 5 (83,16) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done27 : IsSquare 27 ∨ NoPoint 27 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack27 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (83,16)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed27v0
  · exact seed27v1)


private def pack28 : Packet := ⟨127,24,[(16,3), (37,7), (127,24), (1307,247)],[(2,1), (26,5), (58,11), (418,79)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v0 : AllGood 28 127 24 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v1 : AllGood 28 127 24 (26,5) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v2 : AllGood 28 127 24 (58,11) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v3 : AllGood 28 127 24 (418,79) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done28 : IsSquare 28 ∨ NoPoint 28 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack28 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (26,5), (58,11), (418,79)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed28v0
  · exact seed28v1
  · exact seed28v2
  · exact seed28v3)


theorem checked17 (k : ℕ) (lo : 17≤k) (hi : k<29) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done17
  · exact done18
  · exact done19
  · exact done20
  · exact done21
  · exact done22
  · exact done23
  · exact done24
  · exact done25
  · exact done26
  · exact done27
  · exact done28

#print axioms checked17

end OrdowskiExternalMid.OrdowskiMixed
