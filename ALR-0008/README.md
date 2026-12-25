# ALR-0008 | Two finite arithmetic bounds for Ordowski's congruence

[简体中文](README.zh-CN.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md)

**v1.0.0 · L3 for the two stated implications.** Let A(n) count distinct squares modulo n, including zero. Put A=A(n), B=A−1 and assume n>1 and n²−1=KAB. These are supporting finite inequalities; they do not prove the unrestricted conjecture or claim a new composite exclusion.

## 1. Totient-intersection bound

Let I be any subset of the actual prime factors of n for which each p in I has exponent one and all prime divisors of p−1 are at most L. Write rad(m) for the product of distinct primes dividing m and P(L) for the product of primes at most L. Let M be the product of all full prime-power factors of n outside I. Then

`gcd(φ(n), n²−1) ≤ K·P(L)·M·(A/rad(A))·(B/rad(B)).`

There is no bound on the other prime exponents, the number of primes, or the size of n. No estimate for the existence or size of a useful I or L is asserted.

## 2. Two-block rounding and nonzero corner remainder

For coprime integers D,E>1 with n=DE, set X=A(D), C=A(E), u=⌊D²/X⌋ and v=⌊E²/C⌋. Then

`uv < KB < (u+1)(v+1).`

For i,j in {0,1}, let P=(u+i)(v+j). If P≠KB, then with Y=|KB−P| and g=gcd(B,P),

`0 < Y < u+v+1; g divides Y; B < (B/g)(u+v+1).`

In particular the two diagonal corners are nonzero; a mixed corner is not asserted to be nonzero.

## Evidence and reuse

[Exact checked source](proofs/Ordowski224AuditPhi.lean) and [original-count rounding wrapper](proofs/Ordowski224AuditFloor.lean) were compiled with Lean 4.36.0 and pinned Mathlib on 25 December 2026. The publication exports these unchanged sources and their original-count dependency, with reproduction instructions. No new compilation was performed solely for this release.

The proofs are elementary finite arithmetic. No ABC, RH/ERH, Ridout, Vojta, or limiting argument is used. They neither assert a useful smooth subset exists nor force a large common divisor on a particular corner. AI assisted with derivation, formalization and checking. No independent human peer review or priority claim. [License](LICENSE).
