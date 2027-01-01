# ALR-0011 | Whole output-prime cuts and whole input-row matching

[简体中文](README.zh-CN.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md)

**Version 1.0.0 · L3 (Lean kernel verified).**

For any finite nonempty family of integers xᵢ≥2, let A=∏xᵢ. A whole output cut U chooses a subset of the full prime powers q^v_q(A) in A; a whole input selection S gives Qₛ=∏_{i∈S}xᵢ. With g=gcd(Qₛ,U), put d(S,U)=log(Qₛ/g)+log(U/g).

Define the total row deficit and worst matching cost:
- J=Σᵢ(log xᵢ−max_{q|xᵢ} v_q(xᵢ) log q).
- D=max_U min_S d(S,U).

**Theorem: J/4 ≤ D ≤ J.**

Lean verifies the complete finite natural-number statement `OutputCutMinimax.Natural.actualOutputCutMinimax` in [the standalone source](proofs/OutputCutMinimax.lean), including the gcd-reduced numerator and denominator, the full prime-power cuts, and both extrema. It permits all finite ranks, valuations and overlapping prime supports.

For Ordowski's conjecture the rows can be the true local counts xᵢ=A(pᵢ^eᵢ). The theorem provides a quantitative criterion for reconstructing output cuts from whole rows. The cut witnessing the lower bound need not be either prescribed sign share in n±1. This is a supporting theorem, not an exclusion of all composites or a verified form of the separately conjecture-dependent asymptotic arguments.

AI assisted the research, formalization and checks. No claim of originality or independent human peer review.
