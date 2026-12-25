# Sources and provenance

- [OEIS A000224](https://oeis.org/A000224), Thomas Ordowski's conjecture (square image includes zero).
- [Formal Conjectures problem](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/224.lean) and [Left to Solve](https://lefttosolve.com/p/OeisA224.conjecture).
- [Markus Pattung's public partial Lean development](https://github.com/shaivsaga/oeis-a224-partial-lean), context for the problem, not an imported dependency of these two auxiliary results.
- [ALR-0001](../ALR-0001/README.md) contains the separately verified classification up to four distinct factors; [ALR-0007](../ALR-0007/README.md) contains the independently published explicit height bound. The original finite count/CRT module here is unchanged from ALR-0007.

Review date: 2026-12-25. Targeted searches for A000224, totient intersection, and floor remainders, plus checks of the problem's public status, provide context, not a proof of novelty. The two finite inequalities are presented as reusable AI-assisted formal arithmetic results, without asserting priority or independent human peer review. All included Lean source is existing AI-Math-Lab project source or the already-published identical count dependency. No unverified external theorem is assumed in the two results.
