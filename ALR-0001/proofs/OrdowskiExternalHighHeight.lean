/-
Apache License 2.0, source from Left to Solve contributors and @ECqwq, with Codex.
Original PR: https://github.com/lefttosolve2/open-math-agents/pull/260607
Pinned source: 02513339b72352ae008b1efbda07abc647469c0a; SHA256 4b992e0f074f04b8dc7e0550452971e601ac5fce2914ba4a7721c765b8c33faa.
Retain original credits. Adapted only module imports, outer namespace,
unused small-prime/mod assumptions in the final target, module boundaries,
and Lean 4.36 deprecated if-lemma names/non-mathematical lint options.
The proof terms/certificate data are preserved.
-/
import OrdowskiExternalHighBounds

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace OrdowskiExternalHigh
open OeisA224

/-! Closed checks for each high quotient and each possible number of repeated bases. -/
namespace OrdowskiHigh
open OrdowskiThree OrdowskiMixed OrdowskiFamily

def validHeight (k r : ℕ) : Bool :=
  let L := floorList k r 3
  let ss := proposal k r
  decide (k.sqrt^2=k) || decide (¬feasible k L) ||
    (decide (ss.length≤r) && capsCheck k L 0 ss &&
      decide ((fun t : ℕ => 30+t*3)^[4+r-ss.length] ss.sum≤height k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem heightTable (i : Fin 48) : ∀ j : Fin 16,∀ r : Fin 5,
    validHeight (256+16*i.val+j.val) r.val=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem height_bound (l : List PrimePower) (four : l.length=4)
    (ord : l.Pairwise (fun v w => v.p<w.p)) {k : ℕ} (lo : 256≤k) (hi : k<1024)
    (ns : ¬IsSquare k) (big : 512≤productA l)
    (E : (productN l)^2=k*productA l*(productA l-1)+1) : productN l≤2^(height k) := by
  let r := (repeated l).length
  have le : r≤4 := (List.length_filter_le ..).trans four.le
  have h := heightTable ⟨(k-256)/16,by omega⟩ ⟨(k-256)%16,by omega⟩ ⟨r,by omega⟩
  change validHeight (256+16*((k-256)/16)+(k-256)%16) r=true at h
  rw [show 256+16*((k-256)/16)+(k-256)%16=k by omega] at h
  have non : ¬k.sqrt^2=k := by
    intro eq; exact ns ⟨k.sqrt,by simpa [pow_two] using eq.symm⟩
  have possible := feasible_of_solution l four big E _ (floor_valid l ord (by omega) E)
  change feasible k (floorList k r 3) at possible
  simp only [validHeight,decide_eq_false non,not_true_eq_false,decide_eq_false (not_not.mpr possible),
    Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨fit,check⟩,limit⟩ := h
  have bnd := prefix_size l four ord lo hi ns big E (proposal k r) fit check
  exact bnd.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) limit)
end OrdowskiHigh

/-! Exhaustion of small counts in the high-quotient range. -/

end OrdowskiExternalHigh
