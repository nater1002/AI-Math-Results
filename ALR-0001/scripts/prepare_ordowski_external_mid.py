#!/usr/bin/env python3
"""Reproduce the r=4 middle quotient Lean adaptation, from pinned upstream files.

Core: @ECqwq, LTS PR #260195 (with Codex).
Low: @Mapika, LTS PR #13043 (with Codex).
Apache-2.0, copyright 2026 Guillaume Baud and Left to Solve contributors;
retain LICENSE and NOTICE from upstream. Modifications: import local verified
count bridge, isolate namespaces, make unchanged original interval certificates
independently buildable, and state directly the stronger theorem obtained by
omitting upstream's unused small-prime assumption, and updating renamed
Lean 4.36 theorem/tactic identifiers. No mathematical proof steps or
kernel decision certificates are otherwise changed.

Usage:
  python3 prepare_ordowski_external_mid.py MID.lean LOW.lean OUT_DIR
Download upstream originals from the exact immutable URLs in this script's
constants, then verify their SHA-256. No network access is performed by script.
"""
import argparse
import hashlib
import re
from pathlib import Path

MID_URL = "https://raw.githubusercontent.com/ECqwq/open-math-agents/0c606ac9c28b6e706f32fa67749dfba28b5ea0ab/proofs/OeisA224.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.lean"
MID_SHA = "db5c5e6c3639551af45990bb558160a648359368804fa6a099138a2f0df072a0"
LOW_URL = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/904b11c3b0087e806788498dcd15ce1305ec638c/proofs/OeisA224.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean"
LOW_SHA = "0b8265b1c397ed677df5aa43af9899043e6cf2edceeacfb80c6848254c193e98"

def checked_source(path, sha):
    b = Path(path).read_bytes()
    if hashlib.sha256(b).hexdigest() != sha:
        raise ValueError("Upstream source SHA-256 mismatch")
    return b.decode("utf-8")

def adapt_mid(s, p):
    imp='import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1\nimport Mathlib\n'
    assert s.startswith(imp)
    t='''import OrdowskiExternalBase
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Push

/-!
Apache-2.0 derivative of @ECqwq's contribution to Left to Solve (PR #260195),
commit 0c606ac9c28b6e706f32fa67749dfba28b5ea0ab, original SHA-256
db5c5e6c3639551af45990bb558160a648359368804fa6a099138a2f0df072a0.
Changes by AI-Math-Lab: local count-equivalence and ancestor interface imports,
namespace isolation, removal of the unused small-prime premise from the final
theorem. Core scale reduction and exhaustive Pell orbit certificates are
the cited upstream author's work. See corresponding attribution and license.
-/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid
''' + s[len(imp):]
    old='''    OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n k odd card _ kl ku eqn'''
    new='''    ∀ n k : ℕ, Odd n → n.primeFactors.card = 4 →
      16 < k → k < 256 → n^2 ≠ k * OeisA224.a n * (OeisA224.a n - 1) + 1 := by
  intro n k odd card kl ku eqn'''
    assert t.count(old)==1
    t=t.replace(old,new)
    old2='''theorem OMA.solution : OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := OrdowskiMixed.finish OrdowskiMixed.all_checked'''
    new2='''/-- Exact r=4 middle quotient exclusion; no small-prime assumption is used. -/
theorem mid_exclusion : ∀ n k : ℕ, Odd n → n.primeFactors.card = 4 →
    16 < k → k < 256 → n^2 ≠ k * OeisA224.a n * (OeisA224.a n - 1) + 1 :=
  OrdowskiMixed.finish OrdowskiMixed.all_checked

#print axioms mid_exclusion

end OrdowskiExternalMid'''
    assert t.count(old2)==1
    t=t.replace(old2,new2)
    # Lean 4.36 compatibility: renamed theorem aliases and induction alternative.
    # Neither changes any statement or certificate.
    for old, new in (("if_pos","ite_eq_left"),("if_neg","ite_eq_right"),
                     ("if_false","ite_false"),("if_true","ite_true")):
        t=re.sub(r"\b"+old+r"\b",new,t)
    t=t.replace("| h Y ih =>","| ind Y ih =>")
    t=t.replace("by_cases flag : p<x <;> simp [num,den,scales,known,flag] <;> omega",
                "by_cases flag : p<x <;> simp [num,den,scales,known,flag]; omega")
    t=t.replace("· simpa [pp,ordpq,ordqr,ordrs,ordpq.trans ordqr,ordqr.trans ordrs,(ordpq.trans ordqr).trans ordrs]",
                "· simp [pp,ordpq,ordqr,ordrs,ordpq.trans ordqr,ordqr.trans ordrs,(ordpq.trans ordqr).trans ordrs]")
    marker='\nnamespace OrdowskiMixed\n\nprivate def pack17'
    assert t.count(marker)==1
    i=t.index(marker)
    core=t[:i]+'\n#print axioms OrdowskiMixed.finish\n\nend OrdowskiExternalMid\n'
    (p/'OrdowskiExternalMidCore.lean').write_text(core)
    body=t[i+len('\nnamespace OrdowskiMixed\n\n'):]
    j=body.index('theorem all_checked')
    final=body[j:]
    groups=body[:j]
    starts=[(int(m.group(1)),m.start()) for m in re.finditer(r'^private theorem checked(\d+) ',groups,re.M)]
    assert [v for v,_ in starts]==list(range(17,246,12))
    module_names=[]
    left=0
    for k,st in starts:
        m=re.search(r'^  · exact done'+str(min(k+11,255))+r'[ \t]*$',groups[st:],re.M)
        assert m is not None,k
        right=st+m.end()
        while right<len(groups) and groups[right] in '\n \t':
            right+=1
        fragment=groups[left:right]
        assert fragment.count(f'private theorem checked{k} ')==1
        assert not any(kk!=k and f'private theorem checked{kk} ' in fragment for kk,_ in starts)
        fragment=fragment.replace(f'private theorem checked{k} ',f'theorem checked{k} ')
        name=f'OrdowskiExternalMidK{k:03}'
        module_names.append(name)
        (p/f'{name}.lean').write_text(f'''import OrdowskiExternalMidCore
/-! Apache-2.0 derivative of @ECqwq's LTS PR #260195 at 0c606ac9.
This interval's kernel certificates are unchanged; the interval theorem is
public only to permit separate compilation. See OrdowskiExternalMidCore
and accompanying attribution, LICENSE, NOTICE. -/
set_option linter.unusedTactic false -- Cosmetic compatibility lint, not a kernel check.
set_option linter.unnecessarySeqFocus false -- Same cosmetic sequencing diagnostic.
namespace OrdowskiExternalMid.OrdowskiMixed
open OeisA224 OrdowskiThree OrdowskiFamily

'''+fragment.strip()+'\n\n#print axioms checked'+str(k)+'\n\nend OrdowskiExternalMid.OrdowskiMixed\n')
        left=right
    assert not groups[left:].strip(), repr(groups[left:])
    (p/'OrdowskiExternalMid.lean').write_text(''.join(f'import {name}\n' for name in module_names)+'''\n/-! Assemble all 239 middle-quotient certificates from @ECqwq's
Apache-2.0 LTS proof #260195. No extra assumptions. -/
namespace OrdowskiExternalMid
namespace OrdowskiMixed
'''+final)

def adapt_low(s,p):
    s=s[s.find('\n')+1:]
    s=s.replace('namespace OMA.FourPrimeSquareCount','namespace OrdowskiExternalLow\nopen OMA')
    s=s.replace('end OMA.FourPrimeSquareCount','')
    old='''theorem OMA.solution : OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n odd four _ congruence'''
    new='''/-- Directed low-quotient bound for the original count; no small-prime assumption. -/
theorem low_exclusion {n k : ℕ} (odd : Odd n) (four : n.primeFactors.card = 4)
    (eqn : n^2 = k * a n * (a n - 1) + 1) : 16 < k := by'''
    assert s.count(old)==1
    s=s.replace(old,new)
    s=s.replace('FourPrimeSquareCount.primePowerBound','primePowerBound').replace('FourPrimeSquareCount.factorProduct','factorProduct')
    first=s.index('  obtain ⟨k,hk⟩ :=')
    last=s.index('  have pos : 0 < a n',first)
    s=s[:first]+s[last:]
    s='''import OrdowskiExternalBase

/-!
Apache-2.0 derivative of @Mapika's proof with Codex, LTS PR #13043,
commit 904b11c3b0087e806788498dcd15ce1305ec638c, source SHA256
0b8265b1c397ed677df5aa43af9899043e6cf2edceeacfb80c6848254c193e98.
Changes: local compatibility imports and directed theorem for an already
specified exact equation instead of existential extraction from congruence.
Retain author attribution and upstream LICENSE/NOTICE.
-/
'''+s+'''
#print axioms low_exclusion

end OrdowskiExternalLow
'''
    s=s.replace("Finset.prod_le_prod'","Finset.prod_le_prod")
    (p/'OrdowskiExternalLow.lean').write_text(s)

if __name__ == "__main__":
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("mid")
    args.add_argument("low")
    args.add_argument("out")
    a=args.parse_args()
    p=Path(a.out)
    p.mkdir(parents=True,exist_ok=True)
    adapt_mid(checked_source(a.mid,MID_SHA),p)
    adapt_low(checked_source(a.low,LOW_SHA),p)
