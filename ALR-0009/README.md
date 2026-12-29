# ALR-0009 | All-row rounding remainder for Ordowski's congruence

[简体中文](README.zh-CN.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md)

**v1.0.0 · L3, one supporting finite arithmetic theorem.** Let $A(n)$ count distinct squares modulo $n$, including zero. Assume $n>1$ is odd, has at least two distinct prime factors, and satisfies $n^2-1=K A(n)(A(n)-1)$ for a natural number $K$.

For each actual prime $p$ dividing $n$, write $d_p=p^{v_p(n)}$, $x_p=A(d_p)$, and $\rho_p=d_p^2\bmod x_p$. Put

$$
 A=A(n),\quad B=A-1,\quad T=\prod_{p\mid n}\left\lfloor d_p^2/x_p\right\rfloor,\quad Y=KB-T,
$$

$$
 \Phi=\prod_{p\parallel n}(p-1),\qquad G=\gcd(A,\Phi).
$$

The complete formal theorem `Ordowski224.Audit.genuine_all_row_floor_ledger` proves

$$
 Y>0,\qquad AY=n^2-1-\prod_{p\mid n}(d_p^2-\rho_p),
$$

$$
 \forall p\mid n:\ (n/d_p)^2-1\le AY,\qquad
 \Phi\mid T,\quad G\mid Y+K,\quad \gcd(Y,G)=\gcd(K,G),\quad \gcd(B,T)\mid Y.
$$

See the [exact Lean source](proofs/Ordowski224AuditTrueRows.lean). All exponents and all finite ranks satisfying the hypotheses are allowed. This is a necessary condition for a hypothetical solution, not a new composite exclusion or a proof of the whole conjecture. The proof is purely finite arithmetic; no analytic conjecture is assumed.

Previously checked in Lean on 25 December 2026; this release exports the unchanged verified source and exact local dependencies. AI assisted in proof development, formalization and checking. No independent expert human review or priority claim. [MIT License](LICENSE).
