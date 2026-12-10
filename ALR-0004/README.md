# ALR-0004 | Local solubility of the quotient 1786 in Ordowski's congruence

[简体中文](README.zh-CN.md) · Version 1.0.0 · **L3 for the local-solubility theorem**

Let $A(n)$ count all square residues modulo $n$, including zero, and put $F(n)=n^2-1-1786A(n)(A(n)-1)$. For every positive integer modulus $M$, every lower bound $L$, and every prescribed number $r\ge3$ of distinct prime factors, there is an odd $n$ with exactly $r$ distinct prime factors, exponent $5$ at $3$, and all other primes greater than $L$, for which $F(n)\equiv0\pmod M$.

The Lean proof constructs modular targets at every prime power, joins them by the Chinese remainder theorem, and uses Dirichlet's theorem and a square-count recurrence to realize the targets by prime factors. Taking $M$ to be a common multiple of a finite list shows that no fixed finite list of reductions of this equation can exclude the branch by itself. The construction produces modular witnesses. The integer equation remains a separate problem. [Full proof](PROOF.md) · [Reproduction](VERIFICATION.md)

Written extensions treat the five-factor family with the first three prime factors fixed at $3,18913,18973$, and also the split-prime necessary condition from the Pell discriminant. These extensions have separate verification scope. The original conjecture remains open. [Original problem](https://oeis.org/A000224)

The proof and replay were developed by AI in Codex. Priority, independent human review and peer review remain unconfirmed. [Sources](SOURCES.md) · [MIT License](LICENSE)
