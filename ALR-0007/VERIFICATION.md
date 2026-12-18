# Kernel verification and replay

[Result](README.md) · [中文说明](README.zh-CN.md) · [Proof](PROOF.md) · [Sources](SOURCES.md)

## Reproduce from this directory

Use a fresh, unmodified copy with [Elan](https://github.com/leanprover/elan), Git and Python 3.11 or newer. The checked run used Python 3.12, Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Lake 5.0.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) pin the toolchain, roots and full Git dependency graph. The first build may require network access and substantial disk space for upstream packages. Do not run `lake update` to change revisions.

~~~bash
python3 -Bu verify.py
~~~

[verify.py](verify.py) walks the import closure, compares its hash with the reviewed value, runs **lake build** on all 15 local roots, checks every locked Git revision and tracked dependency file, then checks the theorem and its axioms from a new Lean process. The Python script automates the checks; no numerical result is passed to Lean as a proof.

To inspect the Lean result directly, run:

~~~bash
lake build
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Ordowski224ScaleHeight
#check Ordowski224.Scales.ordowski_two_scale_height
#print axioms Ordowski224.Scales.ordowski_two_scale_height
LEAN
~~~

## Expected result

~~~text
Local import closure: 15 modules
Source SHA256: 645e35b091c1a8684472a9e4333efc834bd558a039b5de651f0ce1f47b3e4b1e
Ordowski224.Scales.ordowski_two_scale_height {n : ℕ} (hn : 1 < n) (ho : Odd n) (hr : 5 ≤ n.primeFactors.card)
  (hd : Ordowski224.residueCount n * (Ordowski224.residueCount n - 1) ∣ n ^ 2 - 1) :
  n ≤ (600 * 1728 ^ n.primeFactors.card) ^ (2 * 7 ^ ((Ordowski224.Scales.scaleCount n + 1) / 2))
'Ordowski224.Scales.ordowski_two_scale_height' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

For the digest, concatenate each sorted module name as UTF-8, a zero byte, its exact source bytes and a zero byte, then apply SHA-256. Checkouts must preserve LF line endings. The local build passed with 4,642 Lake jobs using restored upstream dependencies; the job count can vary with the cache. Lake also emitted import advisories for modules using the legacy module layout. They were not kernel failures.

## What is covered?

- [Finite square image](proofs/Ordowski224Corner.lean), [prime powers](proofs/Ordowski224PrimePower.lean), [count density](proofs/Ordowski224CountDensity.lean), and their imported local modules supply the original definition and the estimates needed to rule out a square quotient.
- [Integer identity and parity](proofs/Ordowski224ScaleAlgebra.lean), [growth bounds](proofs/Ordowski224ScaleBounds.lean), and [composition](proofs/Ordowski224ScaleWalk.lean) give the two-step estimate and its global version.
- [Interleaving](proofs/Ordowski224ScalePath.lean), [error transport](proofs/Ordowski224ScaleError.lean), and [actual counts](proofs/Ordowski224ScaleCounts.lean) show that this argument applies without prescribing a particular factorization pattern.
- [Final assembly](proofs/Ordowski224ScaleHeight.lean) starts with the divisibility itself. Natural-number division in the exponent computes the ceiling of half the scale count.

The audit found no added axioms, proof holes or native evaluation in this closure. The three listed foundational axioms are the only axioms of the target theorem. The replay uses the same proof sources and pinned dependencies as the original check. There is no claim of a separate human review, a finite enumeration, or an unrestricted proof of Ordowski's conjecture.
