# Sources and comparison

[Statement](README.md) · [中文说明](README.zh-CN.md) · [Proof](PROOF.md)

Review date: 2026-12-15. These references provide context, not additional mathematical assumptions in the Lean theorem.

1. [OEIS A000224](https://oeis.org/A000224) records Thomas Ordowski's conjecture. The [formal problem statement](https://lefttosolve.com/p/OeisA224.conjecture) uses $n>1$. Here zero belongs to the square image.
2. [Formal Conjectures issue 8766](https://github.com/google-deepmind/formal-conjectures/issues/8766) records earlier cases and squarefree searches. [PR 8773](https://github.com/google-deepmind/formal-conjectures/pull/8773) by raidwaleed describes a subsequence argument for fixed-rank finiteness as well as a two-prime calculation.
3. [Left to Solve PR 260911](https://github.com/lefttosolve2/open-math-agents/pull/260911) by ECqwq, with the predecessors credited there, is the closest effective comparison. The [submitted source](https://github.com/lefttosolve2/open-math-agents/blob/990682f725cb364fff7e250edd6d785d6cb59369/reductions/OeisA224.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean) gives the general-exponent bound $n\le(64\cdot27^r)^{(3^t-1)/2}$ for $r\ge3$ and separately a squarefree bound $n\le(2r\cdot4^r)^{(3^r-1)/2}$. It was an open submission at review. We do not infer acceptance from its availability.
4. We use the same convention of one scale per simple prime and two per repeated prime. The contribution here is to compare the signed integer discrepancies before and after each step, control the exception by parity, and assemble a bound over an ordered path. For $r\ge5$, the logarithm of the displayed bound in [the theorem](README.md) grows as $O(r(\sqrt7)^t)$ instead of $O(r3^t)$. This follows by taking logarithms of the two formulas; the Lean target is the explicit new inequality, not the comparison or the other submission.

The pre-release check covered OEIS, the formal problem page, GitHub issues and submissions, and targeted searches for preprints and mathematical discussions using A000224, Ordowski, height, scales and square residues. It did not identify a complete proof or establish priority. No external proof module from the cited submissions is imported. Existing AI-Math-Results count and density modules are included, with all their local dependencies.
