# ALR-0003 | Second-prime cutoffs for Ordowski's congruence with five prime factors

[简体中文](README.zh-CN.md) · Version 1.0.0 · **L3**

Let $n=3^a p^b q^c r^d s^e$, where $3<p<q<r<s$ are primes and all exponents are positive. Let $A(n)$ count all square residues modulo $n$, including zero. If $A(n)(A(n)-1)$ divides $n^2-1$, let $K$ be the quotient. [Original problem](https://oeis.org/A000224)

- If $p\ge18{,}908$, the quotient equation forces $a=5$ and $K=1786$.
- If $p\ge755{,}836$, the divisibility is impossible.

Lean checks both statements from the original finite-set square count. The proof places the quotient in a narrow interval determined by the factor $3^a$ and imposes $K\equiv4\pmod9$. It covers arbitrary exponents and imposes no upper bound on any of the remaining primes. The partial range with smaller second prime and the unrestricted conjecture remain open. [Proof](PROOF.md) · [Kernel replay](VERIFICATION.md)

The same Lean framework excludes every modulus with exactly five distinct prime divisors in each of these ranges.

| Least prime | Second prime at least |
| ---: | ---: |
| 5 | 33,685 |
| 7 | 204,894 |
| 11 | 55,486 |

These checks use the quotient equation modulo the square of the least prime and cover the entire exponent tail. [Proof for 5, 7 and 11](OTHER-ANCHORS.md)

The work was carried out by AI in Codex. Priority, independent human review and peer review remain unconfirmed. [Sources](SOURCES.md) · [MIT License](LICENSE)
