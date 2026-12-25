import Ordowski224R3MultiCert26
import Ordowski224R3MultiCert38
import Ordowski224R3MultiCert50
import Ordowski224R3MultiCert62
import Ordowski224R3MultiCert74
import Ordowski224R3MultiCert86
import Ordowski224R3MultiCert98
import Ordowski224R3MultiCert110
import Ordowski224R3MultiCert122
import Ordowski224R3MultiCert134
import Ordowski224R3MultiCert146
import Ordowski224R3MultiCert158
import Ordowski224R3MultiCert170
import Ordowski224R3MultiCert182
import Ordowski224R3MultiCert194
import Ordowski224R3MultiCert206
/-!
Adapted from Left to Solve / open-math-agents PR #259968, head a6d0af5638503e45a3bcce202a91ae23f4fd0d86, @ECqwq with Codex, 2026-12-11; original prime-power formula credited @HudZah.
Licensed under the Apache License, Version 2.0. See references/lefttosolve-apache-2.0.txt.
Modifications: aggregate checked groups and original-count many-repeat conclusion.
-/
namespace Ordowski224.R3Ext
namespace OrdowskiThree
theorem all_checked (k : ℕ) (lo : 25<k) (hi : k<214) : IsSquare k ∨ NoPoint k := by
  by_cases h38 : k<38
  · exact checked26 k (by omega) h38
  by_cases h50 : k<50
  · exact checked38 k (by omega) h50
  by_cases h62 : k<62
  · exact checked50 k (by omega) h62
  by_cases h74 : k<74
  · exact checked62 k (by omega) h74
  by_cases h86 : k<86
  · exact checked74 k (by omega) h86
  by_cases h98 : k<98
  · exact checked86 k (by omega) h98
  by_cases h110 : k<110
  · exact checked98 k (by omega) h110
  by_cases h122 : k<122
  · exact checked110 k (by omega) h122
  by_cases h134 : k<134
  · exact checked122 k (by omega) h134
  by_cases h146 : k<146
  · exact checked134 k (by omega) h146
  by_cases h158 : k<158
  · exact checked146 k (by omega) h158
  by_cases h170 : k<170
  · exact checked158 k (by omega) h170
  by_cases h182 : k<182
  · exact checked170 k (by omega) h182
  by_cases h194 : k<194
  · exact checked182 k (by omega) h194
  by_cases h206 : k<206
  · exact checked194 k (by omega) h206
  exact checked206 k (by omega) hi

end OrdowskiThree

theorem many_repeated_excluded : ManyRepeated := OrdowskiThree.finish OrdowskiThree.all_checked

#print axioms many_repeated_excluded
end Ordowski224.R3Ext
