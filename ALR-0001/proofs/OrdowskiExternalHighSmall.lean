/-
Apache License 2.0, source from Left to Solve contributors and @ECqwq, with Codex.
Original PR: https://github.com/lefttosolve2/open-math-agents/pull/260607
Pinned source: 02513339b72352ae008b1efbda07abc647469c0a; SHA256 4b992e0f074f04b8dc7e0550452971e601ac5fce2914ba4a7721c765b8c33faa.
Retain original credits. Adapted only module imports, outer namespace,
unused small-prime/mod assumptions in the final target, module boundaries,
and Lean 4.36 deprecated if-lemma names/non-mathematical lint options.
The proof terms/certificate data are preserved.
-/
import OrdowskiExternalHighHeight

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace OrdowskiExternalHigh
open OeisA224

namespace OrdowskiHigh
open OrdowskiThree OrdowskiMixed

def smallCell (k b : ℕ) : Bool :=
  let z := k*b*(b-1)+1
  let n := z.sqrt
  if n^2=z ∧ n%2=1 then screen n b else true

set_option maxHeartbeats 12000000 in
theorem smallTable (i : Fin 24) :
    ∀ j : Fin 32,∀ c : Fin 256,smallCell (256+32*i.val+j.val) (256+c.val)=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem small_impossible (l : List PrimePower) (four : l.length=4)
    (ord : l.Pairwise (fun v w => v.p<w.p)) (odd : Odd (productN l)) {k : ℕ}
    (kl : 256≤k) (ku : k<1024) (bl : 256≤productA l) (bu : productA l<512)
    (E : (productN l)^2=k*productA l*(productA l-1)+1) : False := by
  let n := productN l
  let b := productA l
  have h := smallTable ⟨(k-256)/32,by omega⟩ ⟨(k-256)%32,by omega⟩ ⟨b-256,by dsimp [b]; omega⟩
  change smallCell (256+32*((k-256)/32)+(k-256)%32) (256+(b-256))=true at h
  rw [show 256+32*((k-256)/32)+(k-256)%32=k by omega,show 256+(b-256)=b by dsimp [b]; omega] at h
  change n^2=k*b*(b-1)+1 at E
  have parity : n%2=1 := Nat.odd_iff.mp odd
  have passed : screen n b=true := by simpa [smallCell,←E,parity] using h
  exact Bool.false_ne_true ((screen_false l four ord).symm.trans passed)
end OrdowskiHigh

end OrdowskiExternalHigh
