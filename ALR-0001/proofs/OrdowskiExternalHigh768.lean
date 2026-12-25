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

theorem range768 (k : ℕ) (lo : 768≤k) (hi : k<784) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 768) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 769) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 770) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 771) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 772) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 773) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 774) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 775) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 776) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 777) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 778) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 779) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 780) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 781) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 782) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 783) h)

private def pack787 : Packet := ⟨34625394242,1234262007,[(505,18),(533,19),(1571,56),(8388,299),(9959,355),(88060,3139),(98019,3494),(186079,6633),(5122152,182585),(5308231,189218),(10430383,371803),(88751295,3163642),(99181678,3535445),(584659685,20840867),(1268501048,45217179),(1853160733,66058046),(34625394242,1234262007),(1940875238285,69184730438)],[(2,1),(785,28),(15738,561),(822417,29316),(16482930,587553),(861343953,30703596),(17263106282,615363281),(902113411025,32156870228)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked787 : NoPoint 787 := by
  apply packed (width:=48) pack787 [4,4,4,4,4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range784 (k : ℕ) (lo : 784≤k) (hi : k<800) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 784) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 785) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 786) h)
  · exact fun _ => checked787
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 788) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 789) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 790) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 791) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 792) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 793) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 794) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 795) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 796) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 797) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 798) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 799) h)

theorem range800 (k : ℕ) (lo : 800≤k) (hi : k<816) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 800) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 801) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 802) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 803) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 804) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 805) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 806) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 807) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 808) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 809) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 810) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 811) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 812) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 813) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 814) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 815) h)

theorem range816 (k : ℕ) (lo : 816≤k) (hi : k<832) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 816) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 817) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 818) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 819) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 820) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 821) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 822) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 823) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 824) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 825) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 826) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 827) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 828) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 829) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 830) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 831) h)

#print axioms range768
#print axioms range784
#print axioms range800
#print axioms range816
end OrdowskiExternalHigh.OrdowskiHighOrbit
