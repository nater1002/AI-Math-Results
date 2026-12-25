import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack38 : Packet := ⟨37,6,[(37,6), (450,73)],[(2,1), (154,25)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed38v0 : AllGood 38 37 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed38v1 : AllGood 38 37 6 (154,25) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v1 : AllGood 39 25 4 (11,2) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v2 : AllGood 39 25 4 (37,6) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v3 : AllGood 39 25 4 (106,17) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed40v1 : AllGood 40 19 3 (18,3) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed40v2 : AllGood 40 19 3 (82,13) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack41 : Packet := ⟨2049,320,[(13,2), (32,5), (397,62), (826,129), (2049,320), (25414,3969)],[(2,1), (9022,1409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed41v0 : AllGood 41 2049 320 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed41v1 : AllGood 41 2049 320 (9022,1409) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed42v1 : AllGood 42 13 2 (58,9) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v1 : AllGood 43 3482 531 (131,20) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v2 : AllGood 43 3482 531 (518,79) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v3 : AllGood 43 3482 531 (15869,2420) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v1 : AllGood 44 199 30 (46,7) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v2 : AllGood 44 199 30 (86,13) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v3 : AllGood 44 199 30 (922,139) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed45v1 : AllGood 45 161 24 (758,113) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v1 : AllGood 46 24335 3588 (278,41) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v2 : AllGood 46 24335 3588 (1838,271) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v3 : AllGood 46 24335 3588 (116378,17159) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed47v1 : AllGood 47 48 7 (233,34) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=46) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed48v1 : AllGood 48 7 1 (34,5) := by
  apply block_cover (width:=48) (blocks:=46) (by decide) (by decide) (by decide) (by decide +kernel)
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


theorem checked38 (k : ℕ) (lo : 38≤k) (hi : k<50) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done38
  · exact done39
  · exact done40
  · exact done41
  · exact done42
  · exact done43
  · exact done44
  · exact done45
  · exact done46
  · exact done47
  · exact done48
  · exact done49


#print axioms checked38
end Ordowski224.R3Ext.OrdowskiThree
