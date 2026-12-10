# A second-prime cutoff when the least prime is 3

Write $n=3^a p^b q^c r^d s^e$, where $3<p<q<r<s$ are primes and all exponents are positive. Let $A(n)$ count distinct square residues modulo $n$, including zero. If $A(n)(A(n)-1)$ divides $n^2-1$, write $K$ for the integer quotient.

1. If $p\ge18{,}908$, then $a=5$ and $K=1786$.
2. If $p\ge755{,}836$, the divisibility is impossible.

The Lean declarations Ordowski224.five_with_three_reduction and Ordowski224.five_with_three_exclusion verify both statements from the original finite-set square count. The proof has no upper limit on the other bases or on any exponent. The smallest-prime-3 branch below the first threshold and the surviving exponent-quotient pair between the thresholds remain open.

## The quotient modulo nine

Since $3\mid n$, the quotient equation gives $K A(A-1)\equiv-1\pmod9$ for $A=A(n)$. Modulo three this forces $A\equiv2\pmod3$. Hence $A=3t+2$ and $A(A-1)\equiv2\pmod9$. Because $2K\equiv8\pmod9$, $K\equiv4\pmod9$. The Lean proof checks the nine possible residues of each variable.

## Fix the factor $3^a$ and bound the other four factors together

Define $\rho(t,f)=t^f/(2A(t^f))$ and
$$ C_a=\big(16\cdot3^a/A(3^a)\big)^2
       =\left(\frac{128\cdot3^a}{3^{a+1}+\delta}\right)^2,\qquad
       \delta=\begin{cases}5 & a\text{ even},\\7 & a\text{ odd}.\end{cases} $$
The quotient-scale identity is $(n/A)^2=C_a Z^2$ with $Z=\rho(p,b)\rho(q,c)\rho(r,d)\rho(s,e)$. Each normalized ratio lies in $[1-1/p,1+1/p]$. The product estimate on the eight factors of $Z^2$ gives $1-8/p\le Z^2$ and $(1-8/p)Z^2\le1$. Also $A\ge p^2/4$ by multiplying the counts for the prime powers at $p,q$. Combining these with the strict lower and upper bounds for $K$ yields
$$
 C_a(1-8/p)<K,\qquad
 K(1-8/p-4/p^2)<C_a.
$$
Both multiplier functions increase with $p$, so each endpoint check applies above its threshold. For $a\ge7$, use the common interval
$$
 C_7\le C_a\le 16384/9 .
$$
The lower bound uses $\delta\le7$ and $3^{a+1}\ge3^8$. The upper bound drops the positive correction $\delta$ from the denominator.

## Exact endpoint checks

| Exponent $a$ | Strict lower endpoint for $K$ | Strict upper endpoint for $K$ when $p\ge18{,}908$ | Integers congruent to 4 modulo 9 inside |
| ---: | ---: | ---: | ---: |
| 1 | 571 | 580 | none |
| 2 | 1291 | 1300 | none |
| 3 | 1534 | 1543 | none |
| 4 | 1741 | 1750 | none |
| 5 | 1777 | 1795 | 1786 |
| 6 | 1804 | 1813 | none |
| at least 7 | 1813 | 1822 | none |

At $p=755{,}836$ the exact inequality $C_5\le1786(1-8/p-4/p^2)$ already holds. This contradicts the strict upper inequality in the only surviving row. The independent integer checker computes $A(3^a)$ as a sum over valuation slices, checks by integer cross multiplication, and agrees with the rational closed-form bounds and both cutoffs.

## Further restrictions on the remaining row

These follow by the same upper product argument and are written corollaries.

- If the other four factors include $j$ repeated prime factors, their first powers have normalized ratios at most one. Replace $8/p$ by $2j/p$ in the upper inequality. With $p\ge18{,}908$, $j=0$ is excluded. For $j=1,2,3$, exclusion follows once $p$ reaches 188,961, 377,919, and 566,878, respectively.
- If those four factors can be paired into two mixed-exponent pairs with gaps at most $D$, apply the [paired-density estimate](https://github.com/nater1002/AI-Math-Results/releases/tag/ALR-0002-v1.0.0) to $Z$. The upper inequality becomes $K(1-(4D+12)/p^2)<C_5$. For $p\ge18{,}908$ and $D\le942$, that upper inequality rules out $K=1786$.

The next aim is the isolated quotient $1786$ where the primes do not admit close pairing. Over-approximating the four primes independently by unit residue classes at moduli $8,16,32,64,7,19,23,47$ left modular solutions in each test. A useful next filter should combine the exact exponent restrictions with the quotient window and prime-factor reconstruction. No exclusion is claimed from these separate-modulus experiments.
