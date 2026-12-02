# Sources and priority check

Reviewed 2026-12-02. We checked the original OEIS entry, the current Formal Conjectures declaration, GitHub issues and PRs, and searches for recent arXiv and publicly indexed papers and repositories. These searches found weaker, related, or finite-range results. They do not establish priority.

- Thomas Ordowski's conjecture and Michel Marcus's direct verification through $10^8$. [OEIS A000224](https://oeis.org/A000224)
- The formal statement uses $n>1$ and the cardinality of the set of square residues. [Formal Conjectures, OEIS/224.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/224.lean)
- Steven Finch and Pascal Sebah give the prime-power square-count formulas. [Squares and Cubes Modulo n](https://arxiv.org/abs/math/0604465)
- Earlier even, prime-power and semiprime cases, and bounded squarefree searches. The four-factor search there covers $n\le10^{17}$. That discussion already uses a quadratic for the final squarefree factor. [Formal Conjectures Issue #8766](https://github.com/google-deepmind/formal-conjectures/issues/8766)
- The result for at most two distinct prime divisors and finiteness at each fixed factor count. Its verifier uses rational ratio intervals and the square-quotient obstruction. [Formal Conjectures PR #8773](https://github.com/google-deepmind/formal-conjectures/pull/8773) · [Proof and verifier](https://github.com/raidwaleed/formal-conjectures/tree/99f552ae28300d391e573b6427ece7bd65e4be3a/research/ordowski-224)
- The earlier publicly available study treats odd prime powers and products of two distinct primes, with a bounded Pell-orbit check. The current search also checked for the four-factor largest-power result. [Agentic conjectures, A000224](https://github.com/umaia1234/agentic-conjectures/blob/main/problems/oeis-a000224/DETAILS.md)
