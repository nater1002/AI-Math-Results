# Extending the second-prime cutoff to 5, 7 and 11

Let $n=t^a p^b q^c r^d s^e$ with five distinct primes in increasing order and positive exponents. Suppose $n^2-1=K A(n)(A(n)-1)$. The [same proof for bounding the four remaining factors](PROOF.md) applies to each fixed least prime $t$, with
$$C_a(t)=\left(\frac{32(t+1)t^a}{t^{a+1}+\delta}\right)^2,
\qquad
\delta=\begin{cases}t+2&a\text{ even},\\2t+1&a\text{ odd}.\end{cases}$$
It gives $C_a(t)(1-8/p)<K$ and $K(1-8/p-4/p^2)<C_a(t)$.

Because $t^2\mid n^2$, the residue of $K$ must admit some $x$ modulo $t^2$ with $Kx(x-1)\equiv-1\pmod{t^2}$. The generated residues are checked by a separate criterion. The quotient is a unit modulo $t^2$, and $K(K-4)$ must be a square. To see the converse, divide a square root by $K$ and use the inverse of two to solve for $x$. For $a\ge j$ each tail is bounded by
$$
\left(\frac{32(t+1)t^j}{t^{j+1}+2t+1}\right)^2
\le C_a(t)\le \big(32(1+1/t)\big)^2.
$$

| Least prime $t$ | Tail starts at $j$ | Allowed residue count modulo $t^2$ | Second-prime threshold |
| ---: | ---: | ---: | ---: |
| 5 | 5 | 6 | 33,685 |
| 7 | 4 | 15 | 204,894 |
| 11 | 4 | 45 | 55,486 |

The residue check and the strict quotient intervals are disjoint above the displayed thresholds. The complete integer interval certificates are in the Lean proof. The code cross-checks the allowed residue sets by the discriminant and independently recomputes the numerical endpoints. Each tail consists of all exponents starting at the stated $j$, so the computation has no exponent cutoff. The conclusion excludes the entire five-prime range for each displayed least prime and second prime at or above its threshold. Smaller second-prime branches remain.
