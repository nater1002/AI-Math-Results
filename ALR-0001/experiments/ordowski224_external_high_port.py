"""Deterministic Lean 4.36 port of Apache-2.0 @ECqwq's public PR #260607.

This is a source preparation utility, not a verifier. Lean checks all resulting
declarations, seed covers, finite height and small-count tables and orbit blocks.
Pinned input:
https://raw.githubusercontent.com/ECqwq/open-math-agents/02513339b72352ae008b1efbda07abc647469c0a/proofs/OeisA224.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.lean
https://github.com/lefttosolve2/open-math-agents/pull/260607
"""
from pathlib import Path
import argparse
import hashlib
import re

parser=argparse.ArgumentParser()
parser.add_argument("source",type=Path)
parser.add_argument("output",type=Path)
args=parser.parse_args()
raw=args.source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="4b992e0f074f04b8dc7e0550452971e601ac5fce2914ba4a7721c765b8c33faa"
s=raw.decode("utf-8")
out=args.output
out.mkdir(parents=True,exist_ok=True)

GROUP_NOTICE="""/-
Apache License 2.0, source from Left to Solve contributors and @ECqwq, with Codex.
Original PR: https://github.com/lefttosolve2/open-math-agents/pull/260607
Pinned source: 02513339b72352ae008b1efbda07abc647469c0a; original SHA256 4b992e0f074f04b8dc7e0550452971e601ac5fce2914ba4a7721c765b8c33faa.
Retain original credits. Adapted only module imports, outer namespace,
unused small-prime/mod assumptions in the final target, and module boundaries.
The proof terms/certificate data are preserved.
-/"""
NOTICE=GROUP_NOTICE.replace("original SHA256","SHA256").replace(
"unused small-prime/mod assumptions in the final target, and module boundaries.",
"unused small-prime/mod assumptions in the final target, module boundaries,\nand Lean 4.36 deprecated if-lemma names/non-mathematical lint options.")
OPTS="""set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
"""
GOPTS="""set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
"""
s=s.replace(
"import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1\nimport Mathlib",
"import OrdowskiExternalBase\nimport Mathlib.Data.Int.Sqrt\nimport Mathlib.Data.List.Sort\nimport Mathlib.Data.Nat.ModEq\nimport Mathlib.Tactic.Push\n\n"+OPTS+"\nnamespace OrdowskiExternalHigh",1)
old="    OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by\n  intro n odd card _ _ k E"
new="    ∀ n : ℕ, Odd n → n.primeFactors.card=4 → ∀ k : ℕ,\n      n^2=k*OeisA224.a n*(OeisA224.a n-1)+1 → k<256 := by\n  intro n odd card k E"
assert old in s
s=s.replace(old,new,1)
pos=s.index("private def pack257")
core=s[:pos].rstrip()
assert core.endswith("namespace OrdowskiHighOrbit")
core=core.rsplit("namespace OrdowskiHighOrbit",1)[0].rstrip()
core=NOTICE+"\n"+core+"\n\nend OrdowskiExternalHigh\n"
for before,after in [("if_pos","ite_eq_left"),("if_neg","ite_eq_right"),("if_true","ite_true"),("if_false","ite_false")]:
    core=re.sub(r"\b"+before+r"\b",after,core)
core=re.sub(r"^private ","",core,flags=re.M)
core=core.replace("| h Y ih =>","| ind Y ih =>")
# Original core's namespace boundaries, not proof or data changes.
ls=core.split("\n")
p1=ls.index("namespace OrdowskiHigh")
p2=next(i for i,l in enumerate(ls) if l.startswith("/-! Closed checks"))
small=next(i for i,l in enumerate(ls) if l.startswith("theorem smallTable"))
p3=max(i for i in range(small+1) if ls[i]=="namespace OrdowskiHigh")
p4=ls.index("namespace OrdowskiFour")
bounds=[0,p1,p2,p3,p4,len(ls)]
names=["OrdowskiExternalHighArithmetic","OrdowskiExternalHighBounds",
       "OrdowskiExternalHighHeight","OrdowskiExternalHighSmall",
       "OrdowskiExternalHighCore"]
mods={}
for j,name in enumerate(names):
    body="\n".join(ls[bounds[j]:bounds[j+1]]).rstrip()
    if j==0:
        mods[name]=body+"\n\nend OrdowskiExternalHigh\n"
    else:
        mods[name]=NOTICE+"\nimport "+names[j-1]+"\n\n"+OPTS+"\nnamespace OrdowskiExternalHigh\nopen OeisA224\n\n"+body+("\n" if j==4 else "\n\nend OrdowskiExternalHigh\n")
# Orbit core does not need the small-count table; check these independently.
finalcore=mods["OrdowskiExternalHighCore"]
mark=finalcore.index("/-! Relate the high-quotient certificate")
mods["OrdowskiExternalHighOrbitCore"]=finalcore[:mark].replace("import OrdowskiExternalHighSmall","import OrdowskiExternalHighHeight").rstrip()+"\n\nend OrdowskiExternalHigh\n"
mods["OrdowskiExternalHighCore"]=NOTICE+"\nimport OrdowskiExternalHighOrbitCore\nimport OrdowskiExternalHighSmall\n\n"+OPTS+"\nnamespace OrdowskiExternalHigh\nopen OeisA224\n\n"+finalcore[mark:]
# 48 checked closed quotient ranges, grouped four at a time.
tail=s[pos:]
parts=[]
start=0
for m in re.finditer(r"^private theorem range(\d+) \(k : ℕ\)[\s\S]*?(?=\n\n)",tail,re.M):
    n=int(m.group(1))
    chunk=tail[start:m.end()].strip()
    parts.append((n,chunk.replace("private theorem range"+str(n),"theorem range"+str(n),1)))
    start=m.end()
assert len(parts)==48 and [a for a,_ in parts]==list(range(256,1024,16))
groups=[]
for j in range(0,len(parts),4):
    group=parts[j:j+4]
    name="OrdowskiExternalHigh"+str(group[0][0])
    groups.append(name)
    body="\n\n".join(b for _,b in group)
    receipt="\n".join("#print axioms range"+str(k) for k,_ in group)
    mods[name]=GROUP_NOTICE+"\nimport OrdowskiExternalHighOrbitCore\n\n"+GOPTS+"\nnamespace OrdowskiExternalHigh.OrdowskiHighOrbit\n\n"+body+"\n\n"+receipt+"\nend OrdowskiExternalHigh.OrdowskiHighOrbit\n"
end=tail[start:].strip()
end=end.replace("theorem OMA.solution : OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := OrdowskiHigh.finish OrdowskiHighOrbit.complete",
    "theorem high_exclusion : ∀ n : ℕ, Odd n → n.primeFactors.card=4 → ∀ k : ℕ, n^2=k*OeisA224.a n*(OeisA224.a n-1)+1 → k<256 := OrdowskiHigh.finish OrdowskiHighOrbit.complete")
assert "theorem high_exclusion" in end and "theorem complete" in end
mods["OrdowskiExternalHigh"]=GROUP_NOTICE+"\nimport OrdowskiExternalHighCore\n"+"\n".join("import "+x for x in groups)+"\n\n"+GOPTS+"\nnamespace OrdowskiExternalHigh\nnamespace OrdowskiHighOrbit\n\n"+end+"\n\n#print axioms high_exclusion\nend OrdowskiExternalHigh\n"
for name,src in mods.items():
    (out/(name+".lean")).write_text(src)
order=names[:3]+["OrdowskiExternalHighSmall","OrdowskiExternalHighOrbitCore","OrdowskiExternalHighCore"]+groups+["OrdowskiExternalHigh"]
(out/"HighGroups.txt").write_text("\n".join(order)+"\n")
print("Prepared",len(mods),"modules from exact upstream. Verify using Lean with the shared original-count compatibility module.")
