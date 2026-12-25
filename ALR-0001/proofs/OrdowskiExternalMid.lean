import OrdowskiExternalMidK017
import OrdowskiExternalMidK029
import OrdowskiExternalMidK041
import OrdowskiExternalMidK053
import OrdowskiExternalMidK065
import OrdowskiExternalMidK077
import OrdowskiExternalMidK089
import OrdowskiExternalMidK101
import OrdowskiExternalMidK113
import OrdowskiExternalMidK125
import OrdowskiExternalMidK137
import OrdowskiExternalMidK149
import OrdowskiExternalMidK161
import OrdowskiExternalMidK173
import OrdowskiExternalMidK185
import OrdowskiExternalMidK197
import OrdowskiExternalMidK209
import OrdowskiExternalMidK221
import OrdowskiExternalMidK233
import OrdowskiExternalMidK245

/-! Assemble all 239 middle-quotient certificates from @ECqwq's
Apache-2.0 LTS proof #260195. No extra assumptions. -/
namespace OrdowskiExternalMid
namespace OrdowskiMixed
theorem all_checked (k : ℕ) (lo : 16<k) (hi : k<256) : IsSquare k ∨ NoPoint k := by
  by_cases h29 : k<29
  · exact checked17 k (by omega) h29
  by_cases h41 : k<41
  · exact checked29 k (by omega) h41
  by_cases h53 : k<53
  · exact checked41 k (by omega) h53
  by_cases h65 : k<65
  · exact checked53 k (by omega) h65
  by_cases h77 : k<77
  · exact checked65 k (by omega) h77
  by_cases h89 : k<89
  · exact checked77 k (by omega) h89
  by_cases h101 : k<101
  · exact checked89 k (by omega) h101
  by_cases h113 : k<113
  · exact checked101 k (by omega) h113
  by_cases h125 : k<125
  · exact checked113 k (by omega) h125
  by_cases h137 : k<137
  · exact checked125 k (by omega) h137
  by_cases h149 : k<149
  · exact checked137 k (by omega) h149
  by_cases h161 : k<161
  · exact checked149 k (by omega) h161
  by_cases h173 : k<173
  · exact checked161 k (by omega) h173
  by_cases h185 : k<185
  · exact checked173 k (by omega) h185
  by_cases h197 : k<197
  · exact checked185 k (by omega) h197
  by_cases h209 : k<209
  · exact checked197 k (by omega) h209
  by_cases h221 : k<221
  · exact checked209 k (by omega) h221
  by_cases h233 : k<233
  · exact checked221 k (by omega) h233
  by_cases h245 : k<245
  · exact checked233 k (by omega) h245
  exact checked245 k (by omega) hi

end OrdowskiMixed

/-- Exact r=4 middle quotient exclusion; no small-prime assumption is used. -/
theorem mid_exclusion : ∀ n k : ℕ, Odd n → n.primeFactors.card = 4 →
    16 < k → k < 256 → n^2 ≠ k * OeisA224.a n * (OeisA224.a n - 1) + 1 :=
  OrdowskiMixed.finish OrdowskiMixed.all_checked

#print axioms mid_exclusion

end OrdowskiExternalMid
