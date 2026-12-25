/-
Apache License 2.0, source from Left to Solve contributors and @ECqwq, with Codex.
Original PR: https://github.com/lefttosolve2/open-math-agents/pull/260607
Pinned source: 02513339b72352ae008b1efbda07abc647469c0a; original SHA256 4b992e0f074f04b8dc7e0550452971e601ac5fce2914ba4a7721c765b8c33faa.
Retain original credits. Adapted only module imports, outer namespace,
unused small-prime/mod assumptions in the final target, and module boundaries.
The proof terms/certificate data are preserved.
-/
import OrdowskiExternalHighCore
import OrdowskiExternalHigh256
import OrdowskiExternalHigh320
import OrdowskiExternalHigh384
import OrdowskiExternalHigh448
import OrdowskiExternalHigh512
import OrdowskiExternalHigh576
import OrdowskiExternalHigh640
import OrdowskiExternalHigh704
import OrdowskiExternalHigh768
import OrdowskiExternalHigh832
import OrdowskiExternalHigh896
import OrdowskiExternalHigh960

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace OrdowskiExternalHigh
namespace OrdowskiHighOrbit

theorem complete (k : ℕ) (lo : 256≤k) (hi : k<1024) : 0<OrdowskiHigh.height k → NoPoint k := by
  by_cases lt640 : k<640
  · by_cases lt448 : k<448
    · by_cases lt352 : k<352
      · by_cases lt304 : k<304
        · by_cases lt272 : k<272
          · exact range256 k (by omega) (by omega)
          · by_cases lt288 : k<288
            · exact range272 k (by omega) (by omega)
            · exact range288 k (by omega) (by omega)
        · by_cases lt320 : k<320
          · exact range304 k (by omega) (by omega)
          · by_cases lt336 : k<336
            · exact range320 k (by omega) (by omega)
            · exact range336 k (by omega) (by omega)
      · by_cases lt400 : k<400
        · by_cases lt368 : k<368
          · exact range352 k (by omega) (by omega)
          · by_cases lt384 : k<384
            · exact range368 k (by omega) (by omega)
            · exact range384 k (by omega) (by omega)
        · by_cases lt416 : k<416
          · exact range400 k (by omega) (by omega)
          · by_cases lt432 : k<432
            · exact range416 k (by omega) (by omega)
            · exact range432 k (by omega) (by omega)
    · by_cases lt544 : k<544
      · by_cases lt496 : k<496
        · by_cases lt464 : k<464
          · exact range448 k (by omega) (by omega)
          · by_cases lt480 : k<480
            · exact range464 k (by omega) (by omega)
            · exact range480 k (by omega) (by omega)
        · by_cases lt512 : k<512
          · exact range496 k (by omega) (by omega)
          · by_cases lt528 : k<528
            · exact range512 k (by omega) (by omega)
            · exact range528 k (by omega) (by omega)
      · by_cases lt592 : k<592
        · by_cases lt560 : k<560
          · exact range544 k (by omega) (by omega)
          · by_cases lt576 : k<576
            · exact range560 k (by omega) (by omega)
            · exact range576 k (by omega) (by omega)
        · by_cases lt608 : k<608
          · exact range592 k (by omega) (by omega)
          · by_cases lt624 : k<624
            · exact range608 k (by omega) (by omega)
            · exact range624 k (by omega) (by omega)
  · by_cases lt832 : k<832
    · by_cases lt736 : k<736
      · by_cases lt688 : k<688
        · by_cases lt656 : k<656
          · exact range640 k (by omega) (by omega)
          · by_cases lt672 : k<672
            · exact range656 k (by omega) (by omega)
            · exact range672 k (by omega) (by omega)
        · by_cases lt704 : k<704
          · exact range688 k (by omega) (by omega)
          · by_cases lt720 : k<720
            · exact range704 k (by omega) (by omega)
            · exact range720 k (by omega) (by omega)
      · by_cases lt784 : k<784
        · by_cases lt752 : k<752
          · exact range736 k (by omega) (by omega)
          · by_cases lt768 : k<768
            · exact range752 k (by omega) (by omega)
            · exact range768 k (by omega) (by omega)
        · by_cases lt800 : k<800
          · exact range784 k (by omega) (by omega)
          · by_cases lt816 : k<816
            · exact range800 k (by omega) (by omega)
            · exact range816 k (by omega) (by omega)
    · by_cases lt928 : k<928
      · by_cases lt880 : k<880
        · by_cases lt848 : k<848
          · exact range832 k (by omega) (by omega)
          · by_cases lt864 : k<864
            · exact range848 k (by omega) (by omega)
            · exact range864 k (by omega) (by omega)
        · by_cases lt896 : k<896
          · exact range880 k (by omega) (by omega)
          · by_cases lt912 : k<912
            · exact range896 k (by omega) (by omega)
            · exact range912 k (by omega) (by omega)
      · by_cases lt976 : k<976
        · by_cases lt944 : k<944
          · exact range928 k (by omega) (by omega)
          · by_cases lt960 : k<960
            · exact range944 k (by omega) (by omega)
            · exact range960 k (by omega) (by omega)
        · by_cases lt992 : k<992
          · exact range976 k (by omega) (by omega)
          · by_cases lt1008 : k<1008
            · exact range992 k (by omega) (by omega)
            · exact range1008 k (by omega) (by omega)

end OrdowskiHighOrbit

theorem high_exclusion : ∀ n : ℕ, Odd n → n.primeFactors.card=4 → ∀ k : ℕ, n^2=k*OeisA224.a n*(OeisA224.a n-1)+1 → k<256 := OrdowskiHigh.finish OrdowskiHighOrbit.complete

#print axioms high_exclusion
end OrdowskiExternalHigh
