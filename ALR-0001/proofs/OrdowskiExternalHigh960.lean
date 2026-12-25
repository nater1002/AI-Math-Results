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

private def pack967 : Packet := ⟨4649532557817485528,149518887194649693,[(311,10),(653,21),(964,31),(6437,207),(26712,859),(86573,2784),(199858,6427),(486289,15638),(686147,22065),(1172436,37703),(10065635,323689),(31369341,1008770),(72804317,2341229),(104173658,3349999),(2156277477,69341209),(66948775445,2152927478),(1341131786377,43127890769),(1408080561822,45280818247),(4157292910021,133689527263),(13879959291885,446349400036),(115196967245101,3704484727551),(129076926536986,4150834127587),(244273893782087,7855318855138),(617624714101160,19861471837863),(1479523321984407,47578262530864),(5056194680054381,162596259430455),(21704302042201931,697963300252684),(135282006933265967,4350376060946559),(156986308975467898,5048339361199243),(449254624884201763,14447054783345045),(4649532557817485528,149518887194649693),(288720273209568304499,9284618060851626011)],[(2,1),(10635,342),(6834758,219791),(327553649533397,10533415255354),(210507302419980522,6769458480565521),(135285698801591282075,4350494783428186142)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked967 : NoPoint 967 := by
  apply packed (width:=48) pack967 [1,1,1,1,1,1] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range960 (k : ℕ) (lo : 960≤k) (hi : k<976) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 960) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 961) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 962) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 963) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 964) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 965) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 966) h)
  · exact fun _ => checked967
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 968) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 969) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 970) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 971) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 972) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 973) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 974) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 975) h)

theorem range976 (k : ℕ) (lo : 976≤k) (hi : k<992) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 976) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 977) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 978) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 979) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 980) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 981) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 982) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 983) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 984) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 985) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 986) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 987) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 988) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 989) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 990) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 991) h)

theorem range992 (k : ℕ) (lo : 992≤k) (hi : k<1008) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 992) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 993) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 994) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 995) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 996) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 997) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 998) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 999) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1000) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1001) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1002) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1003) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1004) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1005) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1006) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1007) h)

theorem range1008 (k : ℕ) (lo : 1008≤k) (hi : k<1024) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1008) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1009) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1010) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1011) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1012) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1013) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1014) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1015) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1016) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1017) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1018) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1019) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1020) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1021) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1022) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1023) h)

#print axioms range960
#print axioms range976
#print axioms range992
#print axioms range1008
end OrdowskiExternalHigh.OrdowskiHighOrbit
