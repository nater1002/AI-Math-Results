# Ordowski's congruence with a repeated smallest prime

Let $A(n)$ count square residues modulo $n$, including zero. For primes $p<q<r<s$ and $e\ge2$, consider $n=p^e qrs$. An even modulus is excluded by parity. Assume the congruence holds for odd $n$ and put $K=(n^2-1)/(A(n)(A(n)-1))$. See the [quotient windows](ordowski224.md), the [other exponent placements](ordowski224-pell.md), and the [source record](../references/ordowski224.md).

## Quotient and prefix bounds

Put $h=p^{e+1}$ and let $c=p+2$ for even $e$, $2p+1$ for odd $e$. In the first-power upper and lower windows at $s$, the upper scale is
$$V_e=\frac{16(p+1)h}{p(h+c)}.$$
In detail,
$$
\left[V_e\frac q{q+1}\frac r{r+1}\frac s{s+1}\right]^2<K
<\left[V_e\frac q{q+1}\frac r{r+1}\right]^2.
$$
Thus $K<256(1+1/p)^2\le4096/9<456$. The ratio lower bound used for the [other placements](ordowski224-second-power.md) works for all four factors here, giving
$$K>256(p/(p+1))^8>4.$$
A square quotient would force $4n<K-4$, impossible for $n\ge3^2\cdot5\cdot7\cdot11$. If $K\le255$, Bernoulli's inequality forces $p<2047$. If $K>255$, nonsquareness implies $K\ge257$. The upper window then gives $p<513$, since $256(1+1/513)^2<257$. Therefore $3\le p<2047$ for every case.

With $p,K$ fixed, let $F=(16(p+1))^2$, $H=Kp^2$. The upper inequality forces $F>H$. For each parity, let $h_0$ be the first allowed power for which $Fh_0^2>H(h_0+c)^2$. It exists because $F>H$. Each parity increases monotonically, and $s>r>q$ gives the weaker necessary condition
$$
K>\frac{Fh_0^2}{p^2(h_0+c)^2}\left(1-\frac1{q+1}\right)^6.
$$
With $U=Fh_0^2$ and $G=H(h_0+c)^2$, Bernoulli gives $q+1<6U/(U-G)$. Applying this calculation to every odd integer $3\le p<2047$, every nonsquare $K$ from 5 through 455, and both parities, after only the lower ratio and $F>H$ exclusions, yields 13,284 cases and $q+1\le1{,}604{,}277$. The verifier uses this value as a conservative inclusive bound for $q$.

With $q$ fixed, repeat the argument at the smaller scale $V_e q/(q+1)$ with $F=(16(p+1)q)^2<2^{72}$ and $H=K(p(q+1))^2$. Again $F>H$. The strict threshold for the new $h_0$ is $c(H+\sqrt{FH})/(F-H)<2cF<2^{85}$. The parity starts at most at $p^4<2^{44}$ and increases by a factor $p^2<2^{22}$. Consequently $h_0<2^{107}$. The lower window and $s>r$ give the fourth-power Bernoulli bound $r+1<4U/(U-G)\le4U<2^{288}$ for this parity.

## Bound the modulus and exhaust the points

With $p,q,r,K$ fixed, set $B=(q+1)(r+1)/4$, $N=4qr(p+1)$, $D=Bp$, and $v=2(p+1)$. Then the limiting scale of the first-power window at $s$ is $N/D$. If $N^2\le KD^2$, the upper window already excludes the branch. Otherwise use the [two adjacent endpoint inequalities](ordowski224-third-power.md) with repeated base $p$, prefix $qr$, and $c_*=2p+1$. With $t$ the floor of the irrational limit center, $t<2N^2$ and it suffices to take
$$h\ge\max\{3KD^2(t+2)^2c_*,\ N^2(2t+1)v\}.$$
Here $N<2^{322}$, $v,c_*<2^{12}$, $KD^2<N^2$, $t+2\le3N^2$ and $2t+1\le5N^2$. Both terms on the right are less than $2^{1949}$. Hence in a counterexample $p^e<2^{1949}$ and the core $M=p^e qr<2^{2258}$.

The [last-prime divisor lemma](../proofs/Ordowski224Corner.lean) starts from the original congruence. The factor $d=(s+1)/2$ divides $A(n)$ and $s\equiv-1\bmod d$. Consequently $d\mid M^2-1$, so $s<2M^2$. This gives $0<y=2A(n)-1<4M^3<2^{6800}$. The earlier first-power ratio bound $s<8M^2$ also gives the stated height.

Enumerate the positive solutions to $x^2-Ky^2=4-K$ in this range by the [denominator-band method](ordowski224-pell.md). Recover the least prime $p$ of $n=x/2$ within its bound and remove its full power $p^e$. Set $T=n/p^e$ and $B'=A(n)/A(p^e)$, requiring integrality. For the target shape $T=qrs$, one has
$$
1+\frac1{q}<\frac{8B'}{T}
 =\left(1+\frac1q\right)\left(1+\frac1r\right)\left(1+\frac1s\right)
 < 1+\frac4q.
$$
The last bound uses $q\ge5$ and $3+3/q+1/q^2<4$. It permits additional exact cutoff by $(8B'-T)q<4T$. Recover the least remaining prime $q$ within the bounds, require $q^2\nmid T$, and check $B'/A(q)$ is integral. The last two prime factors would satisfy
$$rs=T/q,\qquad r+s=4B'/A(q)-T/q-1.$$
The verifier first tests the quadratic discriminant, then independently bisects the expression $r+T/(qr)$ up to $\sqrt{T/q}$ using the square-unit sum for $A(p^e)$. Every ordered integer reconstruction is reported, including any with a composite last factor. The full trial cap covers every theoretically possible $q$.

## Reproduce

Use Python 3.12.14 and SymPy 1.14.0. The cross-check compares sets of Pell points for each quotient with a norm-class orbit search, then compares the terminal reconstructions. The two implementations share the proved search domain and prime-prefix search. The full enumeration runs outside Lean.

~~~bash
python3 experiments/ordowski224_smallest_power.py --check-bounds
python3 experiments/ordowski224_smallest_power.py --self-check
python3 experiments/ordowski224_smallest_power.py --bits 6800 --p-cap 2046 \
  --q-cap 1604277 --trial-cap 1604277 --cross-check
~~~

The [seven completed shards](../checkpoints/ordowski224-smallest-power/full-range.tsv) contain 834,116 positive points across 432 quotients, with zero survivors and zero unresolved prime searches. The additional relaxed run tests all bounded divisor pairs, including nonminimal ones, with a strict cubic inequality for the second prime and an independent prime list. Its orbit enumeration reproduced the point count and its 341 relaxed prefixes were all excluded.

~~~bash
python3 experiments/ordowski224_smallest_power.py --bits 6800 --p-cap 2046 \
  --q-cap 1604277 --relaxed-prefixes
~~~
