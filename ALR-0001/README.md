# ALR-0001 | Two cases of Ordowski's square-residue conjecture

[简体中文](README.zh-CN.md) · Version 1.1.0 · **L2 computer-assisted proof**

Let $A(n)=|\{x^2\bmod n:0\le x<n\}|$, including zero. Ordowski's conjecture asks whether, for $n>1$, $A(n)(A(n)-1)\mid n^2-1$ holds exactly for odd primes. We prove that the divisibility fails in each of the following cases.

1. $n$ has exactly three distinct prime divisors, with arbitrary positive exponents.
2. $n=pqrs^e$ for primes $p<q<r<s$ and any integer $e\ge1$. Version 1.1.0 extends the previous squarefree case to every positive exponent on the largest prime.

The unrestricted conjecture remains open. The results were obtained independently in AI-Math-Lab. Priority is unconfirmed. A related Formal Conjectures PR covers at most two distinct prime divisors, and an issue records bounded searches and earlier special cases. [OEIS A000224](https://oeis.org/A000224) · [PR #8773](https://github.com/google-deepmind/formal-conjectures/pull/8773) · [Issue #8766](https://github.com/google-deepmind/formal-conjectures/issues/8766)

## Proof and verification

The proofs use square counts, strict quotient bounds and necessary residue conditions. For the new case $e\ge2$, two cell generators produced the same 18,374 cells. The primary run examined 516,959,921 third-prime entries, counting each cell separately. A modular filter retained 812 last-prime and exponent-parity pairs. None passed the prime-power divisibility test. The alternate run computed an exact window center throughout and ruled out all 812 pairs using a quadratic in $s^e$.

- [Three-factor proof](notes/ordowski224.md), [four squarefree factors](notes/ordowski224-squarefree4.md), and [four factors with a repeated largest prime](notes/ordowski224-largest-power.md)
- [Reproduction, exact results, and coverage review](VERIFICATION.md)
- [Earlier Lean lemmas](proofs/Ordowski224.lean), [new Lean lemmas](proofs/Ordowski224LargestPower.lean), and [references](references/ordowski224.md)

The supporting Lean declarations passed kernel checking with standard axioms. The complete theorems rely on the written finite reductions and exact enumeration and await end-to-end Lean formalization. Natural next steps are to formalize coverage and to handle a repeated prime in one of the first three positions.

## Authorship and review

The research, code and reports were produced principally by autonomous AI in Codex. The AI-Math-Lab maintainer organizes and publishes the results. The validation reported here includes computational cross-checks and AI proof review. Independent human review and peer review have yet to occur.

## License

The original source code and accompanying documentation included in this result are available under the MIT License to the extent copyright applies. Cited third-party material retains its own terms.

MIT License

Copyright (c) 2026 AI-Math-Lab contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
