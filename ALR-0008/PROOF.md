# Mathematical proof of the stated finite bounds

Let A=A(n)≥2 (the zero and one squares are distinct when n>1), B=A−1, and n²−1=KAB.

**1. Totient intersection.** For the actual prime powers p^e exactly dividing n, the Euler totient of n is the product of p^(e−1)(p−1). Put t=∏_{p outside I} p^(e−1)(p−1). Set G=gcd(φ(n),n²−1). For a prime q>L, all retained simple rows in I have q-valuation zero in their totient, so v_q(G)≤v_q(t). For q≤L, v_q(G)≤v_q(KAB). Since gcd(A,B)=1, the q-valuation of AB equals the sum of excess valuations v_q(A/rad(A))+v_q(B/rad(B)) plus at most one. The product P(L) supplies one q. Thus every prime valuation of G is bounded by the corresponding valuation of K P(L) t (A/rad(A))(B/rad(B)). This number is positive; G divides it. As t≤M (each omitted totient factor is at most its actual prime power), the stated numerical bound follows. No divisibility of an omitted totient into its prime power was needed.

**2. Strict rounding.** CRT gives A=XC, with 2≤X≤D and 2≤C≤E, because the number of distinct squares cannot exceed the modulus. Each count divides n²−1 via the assumed equality. Neither X divides D² nor C divides E²: otherwise one of those integers greater than one would divide both n² and n²−1. Hence writing ρ=D² mod X and η=E² mod C gives D²=Xu+ρ with 1≤ρ<X and E²=Cv+η with 1≤η<C. Both u and v are positive.

Multiply the two lower bounds and the two strict upper bounds. Since Xu,Cv≥1, this yields XC·uv+1 < n² < XC·(u+1)(v+1). Substitute n²=XC·KB+1 and cancel the positive XC to get uv<KB<(u+1)(v+1).

Every corner P=(u+i)(v+j) lies in the closed interval from uv to (u+1)(v+1). If P≠KB, its positive integer distance Y from KB is less than the interval width u+v+1. As g=gcd(B,P) divides KB and P, it divides Y. Therefore 0<g≤Y<u+v+1; multiplication by the positive integer B/g gives B<(B/g)(u+v+1).

The full machine-checked statements, definitions, and all intermediate proof terms are in the included Lean source. These deductions are conditional on the exact original equality; they do not establish that a composite satisfying it exists or that all composites are excluded.
