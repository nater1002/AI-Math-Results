import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

private def pack41 : Packet := ⟨2049,320,[(13,2), (32,5), (397,62), (826,129), (2049,320), (25414,3969)],[(2,1), (9022,1409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed41v0 : AllGood 41 2049 320 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed41v1 : AllGood 41 2049 320 (9022,1409) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done41 : IsSquare 41 ∨ NoPoint 41 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack41 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (9022,1409)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed41v0
  · exact seed41v1)


private def pack42 : Packet := ⟨13,2,[(13,2), (162,25)],[(2,1), (58,9)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed42v0 : AllGood 42 13 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed42v1 : AllGood 42 13 2 (58,9) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done42 : IsSquare 42 ∨ NoPoint 42 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack42 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (58,9)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed42v0
  · exact seed42v1)


private def pack43 : Packet := ⟨3482,531,[(7,1), (13,2), (46,7), (59,9), (341,52), (400,61), (1541,235), (1941,296), (3482,531), (43725,6668)],[(2,1), (131,20), (518,79), (15869,2420)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v0 : AllGood 43 3482 531 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v1 : AllGood 43 3482 531 (131,20) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v2 : AllGood 43 3482 531 (518,79) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v3 : AllGood 43 3482 531 (15869,2420) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done43 : IsSquare 43 ∨ NoPoint 43 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack43 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (131,20), (518,79), (15869,2420)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed43v0
  · exact seed43v1
  · exact seed43v2
  · exact seed43v3)


private def pack44 : Packet := ⟨199,30,[(7,1), (13,2), (20,3), (53,8), (73,11), (126,19), (199,30), (2514,379)],[(2,1), (46,7), (86,13), (922,139)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v0 : AllGood 44 199 30 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v1 : AllGood 44 199 30 (46,7) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v2 : AllGood 44 199 30 (86,13) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v3 : AllGood 44 199 30 (922,139) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done44 : IsSquare 44 ∨ NoPoint 44 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack44 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (46,7), (86,13), (922,139)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed44v0
  · exact seed44v1
  · exact seed44v2
  · exact seed44v3)


private def pack45 : Packet := ⟨161,24,[(7,1), (20,3), (47,7), (114,17), (161,24), (2046,305)],[(2,1), (758,113)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed45v0 : AllGood 45 161 24 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed45v1 : AllGood 45 161 24 (758,113) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done45 : IsSquare 45 ∨ NoPoint 45 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack45 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (758,113)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed45v0
  · exact seed45v1)


private def pack46 : Packet := ⟨24335,3588,[(7,1), (27,4), (34,5), (61,9), (156,23), (997,147), (2150,317), (3147,464), (5297,781), (19038,2807), (24335,3588), (311058,45863)],[(2,1), (278,41), (1838,271), (116378,17159)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v0 : AllGood 46 24335 3588 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v1 : AllGood 46 24335 3588 (278,41) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v2 : AllGood 46 24335 3588 (1838,271) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v3 : AllGood 46 24335 3588 (116378,17159) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done46 : IsSquare 46 ∨ NoPoint 46 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack46 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (278,41), (1838,271), (116378,17159)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed46v0
  · exact seed46v1
  · exact seed46v2
  · exact seed46v3)


private def pack47 : Packet := ⟨48,7,[(7,1), (41,6), (48,7), (617,90)],[(2,1), (233,34)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed47v0 : AllGood 47 48 7 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed47v1 : AllGood 47 48 7 (233,34) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done47 : IsSquare 47 ∨ NoPoint 47 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack47 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (233,34)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed47v0
  · exact seed47v1)


private def pack48 : Packet := ⟨7,1,[(7,1), (90,13)],[(2,1), (34,5)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed48v0 : AllGood 48 7 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed48v1 : AllGood 48 7 1 (34,5) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done48 : IsSquare 48 ∨ NoPoint 48 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack48 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (34,5)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed48v0
  · exact seed48v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done49 : IsSquare 49 ∨ NoPoint 49 := Or.inl ⟨7,by decide⟩


private def pack50 : Packet := ⟨99,14,[(99,14), (1393,197)],[(2,1), (502,71)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed50v0 : AllGood 50 99 14 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed50v1 : AllGood 50 99 14 (502,71) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done50 : IsSquare 50 ∨ NoPoint 50 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack50 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (502,71)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed50v0
  · exact seed50v1)


private def pack51 : Packet := ⟨50,7,[(50,7), (707,99)],[(2,1), (257,36)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed51v0 : AllGood 51 50 7 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed51v1 : AllGood 51 50 7 (257,36) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done51 : IsSquare 51 ∨ NoPoint 51 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack51 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (257,36)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed51v0
  · exact seed51v1)


private def pack52 : Packet := ⟨649,90,[(29,4), (36,5), (101,14), (137,19), (649,90), (9223,1279)],[(2,1), (28,4), (50,7), (310,43), (548,76), (3382,469)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v0 : AllGood 52 649 90 (2,1) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v1 : AllGood 52 649 90 (28,4) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v2 : AllGood 52 649 90 (50,7) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v3 : AllGood 52 649 90 (310,43) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v4 : AllGood 52 649 90 (548,76) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v5 : AllGood 52 649 90 (3382,469) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done52 : IsSquare 52 ∨ NoPoint 52 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack52 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (28,4), (50,7), (310,43), (548,76), (3382,469)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed52v0
  · exact seed52v1
  · exact seed52v2
  · exact seed52v3
  · exact seed52v4
  · exact seed52v5)


theorem checked41 (k : ℕ) (lo : 41≤k) (hi : k<53) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done41
  · exact done42
  · exact done43
  · exact done44
  · exact done45
  · exact done46
  · exact done47
  · exact done48
  · exact done49
  · exact done50
  · exact done51
  · exact done52

#print axioms checked41

end OrdowskiExternalMid.OrdowskiMixed
