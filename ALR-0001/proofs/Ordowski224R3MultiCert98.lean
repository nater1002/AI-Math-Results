import Ordowski224R3MultiCore
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: split source into independent checked quotient group; made checked group theorem public.
-/
namespace Ordowski224.R3Ext.OrdowskiThree
private def pack98 : Packet := ⟨99,10,[(10,1), (89,9), (99,10), (1871,189)],[(2,1), (782,79)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed98v0 : AllGood 98 99 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed98v1 : AllGood 98 99 10 (782,79) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done98 : IsSquare 98 ∨ NoPoint 98 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack98 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (782,79)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed98v0
  · exact seed98v1)


private def pack99 : Packet := ⟨10,1,[(10,1), (189,19)],[(2,1), (79,8)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed99v0 : AllGood 99 10 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=41) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed99v1 : AllGood 99 10 1 (79,8) := by
  apply block_cover (width:=48) (blocks:=41) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done99 : IsSquare 99 ∨ NoPoint 99 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack99 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (79,8)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed99v0
  · exact seed99v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done100 : IsSquare 100 ∨ NoPoint 100 := Or.inl ⟨10,by decide⟩


private def pack101 : Packet := ⟨201,20,[(201,20), (4030,401)],[(2,1), (1618,161)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed101v0 : AllGood 101 201 20 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed101v1 : AllGood 101 201 20 (1618,161) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done101 : IsSquare 101 ∨ NoPoint 101 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack101 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1618,161)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed101v0
  · exact seed101v1)


private def pack102 : Packet := ⟨101,10,[(101,10), (2030,201)],[(2,1), (70,7), (818,81)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed102v0 : AllGood 102 101 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed102v1 : AllGood 102 101 10 (70,7) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed102v2 : AllGood 102 101 10 (818,81) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done102 : IsSquare 102 ∨ NoPoint 102 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack102 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (70,7), (818,81)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed102v0
  · exact seed102v1
  · exact seed102v2)


private def pack103 : Packet := ⟨227528,22419,[(61,6), (71,7), (203,20), (274,27), (477,47), (4567,450), (5044,497), (9611,947), (24266,2391), (33877,3338), (227528,22419), (4584437,451718)],[(2,1), (101,10), (822,81), (13701,1350), (111242,10961), (1854101,182690)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v0 : AllGood 103 227528 22419 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v1 : AllGood 103 227528 22419 (101,10) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v2 : AllGood 103 227528 22419 (822,81) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v3 : AllGood 103 227528 22419 (13701,1350) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v4 : AllGood 103 227528 22419 (111242,10961) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v5 : AllGood 103 227528 22419 (1854101,182690) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done103 : IsSquare 103 ∨ NoPoint 103 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack103 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (101,10), (822,81), (13701,1350), (111242,10961), (1854101,182690)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed103v0
  · exact seed103v1
  · exact seed103v2
  · exact seed103v3
  · exact seed103v4
  · exact seed103v5)


private def pack104 : Packet := ⟨51,5,[(51,5), (1030,101)],[(2,1), (50,5), (418,41)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed104v0 : AllGood 104 51 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed104v1 : AllGood 104 51 5 (50,5) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed104v2 : AllGood 104 51 5 (418,41) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done104 : IsSquare 104 ∨ NoPoint 104 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack104 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (50,5), (418,41)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed104v0
  · exact seed104v1
  · exact seed104v2)


private def pack105 : Packet := ⟨41,4,[(41,4), (830,81)],[(2,1), (338,33)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed105v0 : AllGood 105 41 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed105v1 : AllGood 105 41 4 (338,33) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done105 : IsSquare 105 ∨ NoPoint 105 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack105 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (338,33)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed105v0
  · exact seed105v1)


private def pack106 : Packet := ⟨32080051,3115890,[(31,3), (72,7), (103,10), (175,17), (278,27), (453,44), (1184,115), (4005,389), (81284,7895), (247857,24074), (576998,56043), (824855,80117), (1401853,136160), (2226708,216277), (3628561,352437), (9483830,921151), (32080051,3115890), (651084850,63238951)],[(2,1), (422,41), (3876418,376511), (266124238,25848271)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v0 : AllGood 106 32080051 3115890 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v1 : AllGood 106 32080051 3115890 (422,41) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v2 : AllGood 106 32080051 3115890 (3876418,376511) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v3 : AllGood 106 32080051 3115890 (266124238,25848271) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done106 : IsSquare 106 ∨ NoPoint 106 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack106 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (422,41), (3876418,376511), (266124238,25848271)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed106v0
  · exact seed106v1
  · exact seed106v2
  · exact seed106v3)


private def pack107 : Packet := ⟨962,93,[(21,2), (31,3), (300,29), (331,32), (962,93), (19571,1892)],[(2,1), (8027,776)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed107v0 : AllGood 107 962 93 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed107v1 : AllGood 107 962 93 (8027,776) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done107 : IsSquare 107 ∨ NoPoint 107 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack107 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (8027,776)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed107v0
  · exact seed107v1)


private def pack108 : Packet := ⟨1351,130,[(21,2), (31,3), (52,5), (239,23), (291,28), (530,51), (1351,130), (27550,2651)],[(2,1), (218,21), (322,31), (11338,1091)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v0 : AllGood 108 1351 130 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v1 : AllGood 108 1351 130 (218,21) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v2 : AllGood 108 1351 130 (322,31) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v3 : AllGood 108 1351 130 (11338,1091) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done108 : IsSquare 108 ∨ NoPoint 108 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack108 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (218,21), (322,31), (11338,1091)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed108v0
  · exact seed108v1
  · exact seed108v2
  · exact seed108v3)


private def pack109 : Packet := ⟨158070671986249,15140424455100,[(21,2), (73,7), (94,9), (261,25), (1138,109), (1399,134), (9532,913), (58591,5612), (68123,6525), (331083,31712), (730289,69949), (1061372,101661), (3914405,374932), (8890182,851525), (181718045,17405432), (372326272,35662389), (1298696861,124392599), (1671023133,160054988), (4640743127,444502575), (20233995641,1938065288), (24874738768,2382567863), (169482428249,16233472466), (1041769308262,99783402659), (1211251736511,116016875125), (5886776254306,563850903159), (12984804245123,1243718681443), (18871580499429,1807569584602), (69599545743410,6666427435249), (158070671986249,15140424455100), (3231012985468390,309474916537249)],[(2,1), (2182,209), (31394,3007), (11012926,1054847), (753542726,72176303), (264340640194,25319241343), (3803237637782,364284097841), (1334164921633402,127789823076049)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v0 : AllGood 109 158070671986249 15140424455100 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v1 : AllGood 109 158070671986249 15140424455100 (2182,209) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v2 : AllGood 109 158070671986249 15140424455100 (31394,3007) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v3 : AllGood 109 158070671986249 15140424455100 (11012926,1054847) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v4 : AllGood 109 158070671986249 15140424455100 (753542726,72176303) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v5 : AllGood 109 158070671986249 15140424455100 (264340640194,25319241343) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v6 : AllGood 109 158070671986249 15140424455100 (3803237637782,364284097841) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v7 : AllGood 109 158070671986249 15140424455100 (1334164921633402,127789823076049) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done109 : IsSquare 109 ∨ NoPoint 109 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack109 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2182,209), (31394,3007), (11012926,1054847), (753542726,72176303), (264340640194,25319241343), (3803237637782,364284097841), (1334164921633402,127789823076049)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed109v0
  · exact seed109v1
  · exact seed109v2
  · exact seed109v3
  · exact seed109v4
  · exact seed109v5
  · exact seed109v6
  · exact seed109v7)


theorem checked98 (k : ℕ) (lo : 98≤k) (hi : k<110) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done98
  · exact done99
  · exact done100
  · exact done101
  · exact done102
  · exact done103
  · exact done104
  · exact done105
  · exact done106
  · exact done107
  · exact done108
  · exact done109


#print axioms checked98
end Ordowski224.R3Ext.OrdowskiThree
