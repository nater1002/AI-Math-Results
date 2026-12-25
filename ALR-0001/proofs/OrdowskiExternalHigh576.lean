/-
Apache License 2.0, source from Left to Solve contributors and @ECqwq, with Codex.
Original PR: https://github.com/lefttosolve2/open-math-agents/pull/260607
Pinned source: 02513339b72352ae008b1efbda07abc647469c0a; original SHA256 4b992e0f074f04b8dc7e0550452971e601ac5fce2914ba4a7721c765b8c33faa.
Retain original credits. Adapted only module imports, outer namespace,
unused small-prime/mod assumptions in the final target, and module boundaries.
The proof terms/certificate data are preserved.
-/
import OrdowskiExternalHighOrbitCore

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace OrdowskiExternalHigh.OrdowskiHighOrbit

private def pack577 : Packet := ⟨1153,48,[(1153,48),(55368,2305)],[(2,1),(25390,1057)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked577 : NoPoint 577 := by
  apply packed (width:=48) pack577 [6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack582 : Packet := ⟨193,8,[(193,8),(9288,385)],[(2,1),(4270,177)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked582 : NoPoint 582 := by
  apply packed (width:=48) pack582 [7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack589 : Packet := ⟨41423166067036218751,1706811823063746000,[(73,3),(97,4),(267,11),(631,26),(9732,401),(10363,427),(40821,1682),(377752,15565),(796325,32812),(3563052,146813),(4359377,179625),(51516199,2122688),(158907974,6547689),(1004964043,41408822),(1163872017,47956511),(2168836060,89365333),(3332708077,137321844),(5501544137,226687177),(19837340488,817383375),(45176225113,1861453927),(155366015827,6401745156),(200542240940,8263199083),(355908256767,14664944239),(556450497707,22928143322),(912358754474,37593087561),(6030603024551,248486668688),(19004167828127,783053093625),(215076449133948,8862070698563),(234080616962075,9645123792188),(1151398916982248,47442565867315),(2536878450926571,104530255526818),(23983304975321387,988214865608677),(74486793376890732,3069174852352849),(98470098352212119,4057389717961526),(1551538268660072517,63930020621775739),(3201546635672357153,131917430961513004),(7954631540004786823,327764882544801747),(11156178175677143976,459682313506314751),(41423166067036218751,1706811823063746000),(1999468149393415644024,82386649820566122751)],[(2,1),(2354,97),(32982,1359),(5911206,243567),(3860948198,159087599),(17509596454,721470353),(691979173046,28512505103),(3138160745302,129305660849),(2049713049174294,84456954848817),(367360209982600518,15136813750710609),(5146965297741278146,212077010455134847),(922465831650473956498,38009542420908726751)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked589 : NoPoint 589 := by
  apply packed (width:=48) pack589 [6,6,6,6,6,6,6,6,6,6,6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range576 (k : ℕ) (lo : 576≤k) (hi : k<592) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 576) h)
  · exact fun _ => checked577
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 578) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 579) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 580) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 581) h)
  · exact fun _ => checked582
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 583) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 584) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 585) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 586) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 587) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 588) h)
  · exact fun _ => checked589
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 590) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 591) h)

private def pack592 : Packet := ⟨73,3,[(73,3),(3528,145)],[(2,1),(1630,67)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked592 : NoPoint 592 := by
  apply packed (width:=48) pack592 [8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack598 : Packet := ⟨1574351,64380,[(49,2),(220,9),(269,11),(4255,174),(8779,359),(135940,5559),(144719,5918),(714816,29231),(1574351,64380),(76283664,3119471)],[(2,1),(366,15),(1198,49),(11958,489),(39102,1599),(390262,15959),(1276134,52185),(35350538,1445591)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked598 : NoPoint 598 := by
  apply packed (width:=48) pack598 [8,8,8,8,8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack607 : Packet := ⟨164076033968,6659640783,[(25,1),(49,2),(74,3),(271,11),(1971,80),(2242,91),(35601,1445),(37843,1536),(73444,2981),(331619,13460),(405063,16441),(9648068,391603),(10053131,408044),(49860592,2023779),(59913723,2431823),(109774315,4455602),(1706528448,69265853),(1816302763,73721455),(14420647789,585316038),(45078246130,1829669569),(59498893919,2414985607),(104577140049,4244655176),(164076033968,6659640783),(7980226770513,323907412760)],[(2,1),(1823,74),(554193,22494),(89262990,3623073),(27134767130,1101366223),(3714249887345,150756752402)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked607 : NoPoint 607 := by
  apply packed (width:=48) pack607 [10,10,10,10,10,10] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range592 (k : ℕ) (lo : 592≤k) (hi : k<608) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked592
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 593) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 594) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 595) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 596) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 597) h)
  · exact fun _ => checked598
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 599) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 600) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 601) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 602) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 603) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 604) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 605) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 606) h)
  · exact fun _ => checked607

private def pack617 : Packet := ⟨3363593612801313,135413180018248,[(25,1),(149,6),(621,25),(1391,56),(2012,81),(13463,542),(28938,1165),(71339,2872),(456972,18397),(528311,21269),(1513594,60935),(6582687,265009),(34427029,1385980),(41009716,1650989),(2002893397,80633452),(2043903113,82284441),(12222408962,492055657),(50933538961,2050507069),(114089486884,4593069795),(165023025845,6643576864),(1104227641954,44454530979),(2373478309753,95552638822),(5851184261460,235559808623),(37480583878513,1508911490560),(43331768139973,1744471299183),(124144120158459,4997854088926),(539908248773809,21735887654887),(2823685364027504,113677292363361),(3363593612801313,135413180018248),(164276178778490528,6613509933239265)],[(2,1),(76822744845656390,3092767252764817)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked617 : NoPoint 617 := by
  apply packed (width:=48) pack617 [1,1] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range608 (k : ℕ) (lo : 608≤k) (hi : k<624) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 608) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 609) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 610) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 611) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 612) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 613) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 614) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 615) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 616) h)
  · exact fun _ => checked617
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 618) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 619) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 620) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 621) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 622) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 623) h)

theorem range624 (k : ℕ) (lo : 624≤k) (hi : k<640) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 624) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 625) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 626) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 627) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 628) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 629) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 630) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 631) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 632) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 633) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 634) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 635) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 636) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 637) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 638) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 639) h)

#print axioms range576
#print axioms range592
#print axioms range608
#print axioms range624
end OrdowskiExternalHigh.OrdowskiHighOrbit
