# Sources and attribution

- [OEIS A000224](https://oeis.org/A000224): original square-count sequence and Thomas Ordowski's congruence question.
- Steven R. Finch and Pascal Sebah, [Squares and Cubes Modulo n](https://arxiv.org/abs/math/0604465): background on prime-power square counts.
- Markus Pattung, [Square residues and Ordowski's congruence](https://github.com/shaivsaga/oeis-a224-partial-lean): related partial proofs and fixed-rank finiteness.
- [Formal Conjectures, OEIS 224](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/224.lean) and [Left to Solve](https://lefttosolve.com/p/OeisA224.conjecture): related open formal problem.
- This repository's [ALR-0001](../ALR-0001/SOURCES.md), [ALR-0005](../ALR-0005/README.md) and [ALR-0008](../ALR-0008/README.md): previously released dependencies and related finite rounding bounds.

A targeted public-source search on 29 December 2026 checked the problem statement and related proofs. This result uses the familiar CRT multiplicativity, odd-prime count, integer division and divisibility; no priority claim is made. The two newly exported source modules were previously checked on 25 December 2026. All other local Lean dependencies are unchanged copies already publicly released in ALR-0001/0005/0007 or ALR-0008. The proof and prose were prepared with AI assistance; no separate human peer review is claimed.
