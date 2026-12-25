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

theorem range832 (k : ℕ) (lo : 832≤k) (hi : k<848) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 832) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 833) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 834) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 835) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 836) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 837) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 838) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 839) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 840) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 841) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 842) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 843) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 844) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 845) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 846) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 847) h)

theorem range848 (k : ℕ) (lo : 848≤k) (hi : k<864) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 848) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 849) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 850) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 851) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 852) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 853) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 854) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 855) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 856) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 857) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 858) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 859) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 860) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 861) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 862) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 863) h)

theorem range864 (k : ℕ) (lo : 864≤k) (hi : k<880) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 864) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 865) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 866) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 867) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 868) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 869) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 870) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 871) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 872) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 873) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 874) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 875) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 876) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 877) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 878) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 879) h)

theorem range880 (k : ℕ) (lo : 880≤k) (hi : k<896) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 880) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 881) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 882) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 883) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 884) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 885) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 886) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 887) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 888) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 889) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 890) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 891) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 892) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 893) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 894) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 895) h)

#print axioms range832
#print axioms range848
#print axioms range864
#print axioms range880
end OrdowskiExternalHigh.OrdowskiHighOrbit
