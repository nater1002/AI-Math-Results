# ALR-0010 | Signed integral quadratic certificate for Ordowski's congruence

[简体中文](README.zh-CN.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md)

**Version 1.0.0 · L3 (Lean kernel verified, scoped certificate).**

Let A(n) count the distinct quadratic residues modulo n, including zero. If n>1 and A(n)(A(n)−1) divides n²−1, write A=A(n) and n²−1=KA(A−1). There exist integer shares a,b,c,d,u,v with

**ab=A, cd=A−1, uac=n−1, vbd=n+1, uv=K.**

Put h=ua²−vd², j=vb²−uc², U=ju. In the integral quadratic algebra with α²=(K−2)α−1, set ξ=A(1+α)−1 and λ=b(1+α)+uc. Then

**hj=K−4, Ua²=KA−2+2n, aλ=ξ+n, λ²=Uξ, Nm(ξ)=n², Nm(λ)=nU.**

The certificate also checks the traces, integrality of λ, and positivity at every real root of the defining polynomial if K>2, hence at both distinct roots when K>4.

The exact statement is `Ordowski224.OrientedSigned.actualCountCertificate` in [Lean source](proofs/Ordowski224OrientedSignedCertificate.lean). The shares are constructed from the original divisibility, without assuming coprimality of the two columns, so shared factors at 2 are included. All prime counts and exponents are allowed.

**Scope:** a necessary algebraic certificate, not a new composite exclusion. The further narrow ideal-class application is not certified here; the unrestricted conjecture remains open. No unproved external mathematical conjecture is assumed. AI assisted the research and formalization; no independent expert human review or priority claim is made.
