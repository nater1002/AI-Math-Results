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

private def pack904 : Packet := ⟨451,15,[(451,15),(27090,901)],[(2,1),(450,15),(12658,421)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked904 : NoPoint 904 := by
  apply packed (width:=48) pack904 [6,6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range896 (k : ℕ) (lo : 896≤k) (hi : k<912) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 896) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 897) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 898) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 899) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 900) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 901) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 902) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 903) h)
  · exact fun _ => checked904
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 905) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 906) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 907) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 908) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 909) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 910) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 911) h)

theorem range912 (k : ℕ) (lo : 912≤k) (hi : k<928) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 912) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 913) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 914) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 915) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 916) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 917) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 918) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 919) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 920) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 921) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 922) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 923) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 924) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 925) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 926) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 927) h)

theorem range928 (k : ℕ) (lo : 928≤k) (hi : k<944) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 928) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 929) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 930) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 931) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 932) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 933) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 934) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 935) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 936) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 937) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 938) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 939) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 940) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 941) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 942) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 943) h)

theorem range944 (k : ℕ) (lo : 944≤k) (hi : k<960) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 944) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 945) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 946) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 947) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 948) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 949) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 950) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 951) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 952) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 953) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 954) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 955) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 956) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 957) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 958) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 959) h)

#print axioms range896
#print axioms range912
#print axioms range928
#print axioms range944
end OrdowskiExternalHigh.OrdowskiHighOrbit
