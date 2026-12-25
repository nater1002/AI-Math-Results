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

theorem range704 (k : ℕ) (lo : 704≤k) (hi : k<720) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 704) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 705) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 706) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 707) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 708) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 709) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 710) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 711) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 712) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 713) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 714) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 715) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 716) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 717) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 718) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 719) h)

private def pack724 : Packet := ⟨2469645423824185801,91783649341730970,[(27,1),(269,10),(296,11),(1157,43),(1453,54),(2610,97),(6673,248),(9283,345),(43805,1628),(228308,8485),(272113,10113),(1044647,38824),(3406054,126585),(11262809,418579),(194873807,7242428),(206136616,7661007),(401010423,14903435),(607147039,22564442),(1615304501,60032319),(2222451540,82596761),(28284722981,1051193451),(30507174521,1133790212),(89299072023,3318773875),(119806246544,4452564087),(209105318567,7771337962),(328911565111,12223902049),(5800601925454,215577672795),(17730717341473,658956920434),(58992753949873,2192448434097),(194708979191092,7236302222725),(253701733140965,9428750656822),(1463217644895917,54380055506835),(6106572312724633,226948972684162),(7569789957620550,281329028190997),(21246152227965733,789607029066156),(28815942185586283,1070936057257153),(50062094413552016,1860543086323309),(179002225426242331,6652565316227080),(229064319839794347,8513108402550389),(2240581103984391454,83270540939180581),(2469645423824185801,91783649341730970),(130662143142842053106,4856020306709191021)],[(2,1),(726,27),(7238,269),(42352,1574),(422094,15687),(21208858,788221),(24614912,914806),(1236819696,45966042),(12326551778,458112689),(72126606742,2680564229),(718837479264,26715384522),(36119257813168,1342361644966),(41919859738622,1557939317761),(2106337336419066,78281410609107),(20992450494824768,780178278409334),(122833558699965682,4565073257219609),(1224199635798110034,45497021156332407),(61512071275764850678,2286078125140723861)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked724 : NoPoint 724 := by
  apply packed (width:=48) pack724 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range720 (k : ℕ) (lo : 720≤k) (hi : k<736) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 720) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 721) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 722) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 723) h)
  · exact fun _ => checked724
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 725) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 726) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 727) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 728) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 729) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 730) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 731) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 732) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 733) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 734) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 735) h)

private def pack742 : Packet := ⟨263091151,9658380,[(109,4),(572,21),(681,25),(3296,121),(27049,993),(30345,1114),(209119,7677),(239464,8791),(2124831,78005),(8738788,320811),(10863619,398816),(63056883,2314891),(263091151,9658380),(14269979037,523867411)],[(2,1),(1062,39),(77170,2833),(1258010,46183),(91398078,3355329),(6640335658,243774391)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked742 : NoPoint 742 := by
  apply packed (width:=48) pack742 [5,5,5,5,5,5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range736 (k : ℕ) (lo : 736≤k) (hi : k<752) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 736) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 737) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 738) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 739) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 740) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 741) h)
  · exact fun _ => checked742
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 743) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 744) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 745) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 746) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 747) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 748) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 749) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 750) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 751) h)

theorem range752 (k : ℕ) (lo : 752≤k) (hi : k<768) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 752) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 753) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 754) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 755) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 756) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 757) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 758) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 759) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 760) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 761) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 762) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 763) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 764) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 765) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 766) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 767) h)

#print axioms range704
#print axioms range720
#print axioms range736
#print axioms range752
end OrdowskiExternalHigh.OrdowskiHighOrbit
