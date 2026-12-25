import Ordowski224R3OneData
/-!
Adapted from Left to Solve / open-math-agents PR #140271, head 086c7588160c2566e23f4694d17bdbed6b32bced, author claude, 2026-11-30.
Apache License 2.0; see references/lefttosolve-apache-2.0.txt.
Modifications: partitioned original per-packet kernel checks.
-/
namespace Ordowski224.R3ExtOne.A224Leaf
set_option maxHeartbeats 0 in
theorem pc240 : check (P 240) (hdr 240).1 (hdr 240).2 [] = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pc241 : check (P 241) (hdr 241).1 (hdr 241).2 [] = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pc242 : check (P 242) (hdr 242).1 (hdr 242).2 [] = true := by decide +kernel

#print axioms pc240
#print axioms pc241
#print axioms pc242
end Ordowski224.R3ExtOne.A224Leaf
