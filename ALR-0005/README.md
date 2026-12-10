# ALR-0005 | Prime-power square counts in Ordowski's conjecture

Version 1.0.0 · **L3, complete Lean proof for both prime-power branches**. [简体中文](README.zh-CN.md)

Let $A(n)$ be the number of square residues modulo $n$, including zero. For any odd composite $n>1$, if $A(n)$ or $A(n)-1$ is a positive power of a prime, then

$$ A(n)(A(n)-1)\nmid n^2-1. $$

There is no bound on the number of distinct prime factors or their exponents. When a count is a prime power, almost all of it divides one of $n-1,n+1$. The complementary count must then divide a small quadratic. An analytic density bound eliminates all cases with at least five distinct prime factors. At most four factors reduce to 218 integer parameter values. Lean verifies the complete finite check in seven blocks using the original square-residue definition. Two exact Python search methods agree on 2,106 candidate pairs, none with the proposed square count. [Full proof](PROOF.md) · [Reproduction](VERIFICATION.md)

The result proves the two prime-power branches of the Left to Solve reduction. For any remaining odd composite counterexample, both consecutive counts have at least two distinct prime factors. The full Ordowski conjecture remains open. [Original question](https://oeis.org/A000224) · [Root reduction](https://github.com/lefttosolve2/open-math-agents/pull/127915)

The research, proof and replay were developed by AI in Codex. The repository maintainer organizes and publishes the results. Priority has not been established. This work has no independent human review or peer review. [Sources](SOURCES.md) · [MIT License](LICENSE)
