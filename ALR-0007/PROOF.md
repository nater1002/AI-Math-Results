# Proof of the two-scale height bound

[English report](README.md) · [中文报告](README.zh-CN.md) · [Lean replay](VERIFICATION.md)

Let $n>1$ be odd, $r=\omega(n)\ge5$, $A(n)$ the number of distinct squares modulo $n$ including zero, and
$t=\sum_{p^e\parallel n}\min(e,2)$. Suppose $n^2-1=K A(n)(A(n)-1)$ for an integer $K$. We prove

$$
n\le (600\cdot1728^r)^{2\cdot 7^{\lceil t/2\rceil}}.
$$

## 1. A path of exact integer pairs

Write $S=2^r$. The original CRT count satisfies $A(uv)=A(u)A(v)$ for
coprime $u,v$, and for odd primes $p$ and exponents $e\ge1$,
$$
2A(p)=p+1,\qquad 2(p+1)A(p^e)=p^{e+1}+c_e,\qquad
c_e=\begin{cases}p+2 & e\ {\rm even},\\2p+1 & e\ {\rm odd}.\end{cases}
$$
See the [prime power proof](proofs/Ordowski224PrimePower.lean).
In particular $n/A(n)\le 3^r$, $A(n)\ge 2$ and $K\le2\cdot9^r$.
For the nonsquare condition, the [density estimates for $r\ge5$](proofs/Ordowski224CountDensity.lean) give
$A(n)\ge1008$ and $n^2/A(n)^3\le1/3$; also $n/A(n)\ge(3/2)^r$.
Thus $4<K\le2A(n)/3\le 2n/3$. If $K=k^2$ with $k>0$, then
$(k(2A(n)-1)-2n)(k(2A(n)-1)+2n)=K-4$ is positive but exceeds $4n$,
a contradiction.

A state $(U,V)$ of positive integers starts at $(1,1)$ and ends at
$(n,S A(n))$. A step has positive integers $x,d,g$, with $x,d$ odd,
$d\le x$, $g\ge d$ and $d^2\le 5g$. Use either orientation
$$
(z,w)=(x,x+d)\ \text{(forward)},\quad
(z,w)=(x+d,x)\ \text{(backward)},\qquad
gU'=zU,\quad gV'=wV.
$$
Sort the following steps by nondecreasing scale $s=x/d$:
* For $p$ occurring once take $(x,d,g)=(p,1,1)$ forward.
* For $p^e$, $e\ge2$, first use $(p,1,1)$ backward, then
  $(p^{e+1},c_e,p(p+1))$ forward.

For a repeated prime the two scales are strictly ordered since
$p^2>c_e$. Thus the integer state exists at every prefix: its local
contribution goes from $(1,1)$ to $(p+1,p)$ to $(p^e,2A(p^e))$.
Other primes may be interleaved arbitrarily subject to the order.
In particular the common divisor $g$ in the last step is accounted for,
not treated as extra size. Every scale belongs to $[1,n]$.

## 2. An integral norm at each prefix

Use the signed nonzero integer
$$
D=(S U)^2-K V^2,\qquad \mathcal E=|D|/V^2.
$$
It cannot vanish because then $K=(SU/V)^2$ would be an integer square. At the end $\mathcal E=(K A(n)-1)/A(n)^2\le K3^r/n$.
For a step of scale $s$ we have
$$
\mathcal E\le 4\mathcal E'+3K/s
$$
because $(S U/V)^2=(S U'/V')^2(w/z)^2$,
$(w/z)^2\le4$ and $|(w/z)^2-1|\le 3/s$.
Induction from the end using the nondecreasing scales gives
$$
\mathcal E\,s\le 8^t K3^r\le L,\qquad L=6\cdot1728^r.
$$
Indeed $t\le2r$ and $K\le2\cdot9^r$. The constants are chosen loosely.
Put $W=100 L V$ and $b=g/d$. Then
$$
b\ge1,\quad d\le5b,\quad g\le5b^2,\quad
100s|D|\le W^2,\qquad W'b\le 2Ws\le W^3. \tag{1}
$$

## 3. A two-step gain and its one exceptional case

Direct expansion gives the **exact** identity
$$
4g^2D'-d^2D=(2x+d)h,\qquad
h=\begin{cases}
D(2x-d)-4dK V^2 &\text{forward},\\
D(2x-d)+4d(SU)^2 &\text{backward}.
\end{cases}\tag{2}
$$
It is the extra factor $2x+d$ in a relation between two **different**
numerators, not just nonvanishing of each, that supplies the improvement.

Call a step regular if $h\ne0$. Then either $d^2|D|\ge x$ or
$4g^2|D'|\ge x$. For the former, $100s^2\le dW^2\le5b^2W^2$ so
$W'\le W^2$. For the latter, if a next step exists, then
$100xs'\le4g^2(W')^2$ and
$$
W''b'\le 2W's'\le \frac{8g^2(W')^3}{100x}
\le\frac{16g W (W')^2}{100}\le W(W'b)^2.
$$
Here $W'/x\le2W/g$. Since $g\le 5b^2$, the last inequality uses $16\cdot5/100\le1$. Consequently every regular step with a successor gives
$$
W''b'\le\max\{W^6,W(W'b)^2\}\le W^7. \tag{3}
$$
If the first two steps of a triple are regular then
$$
W'''b''\le\max\{(W')^6,W'(W''b')^2\}
\le\max\{W^{18},W^{17}\}=W^{18}.\tag{4}
$$

An exceptional step has
$$
(SU)^2(4z^2-d^2)=KV^2(4w^2-d^2).
$$
Both parenthesized factors are odd. Hence $(SU)^2$ and $KV^2$ have
the same 2-adic valuation. The next state has unequal valuations since
$z,w$ have opposite parities and $g^2$ divides both updated expressions.
Two exceptional steps cannot be consecutive. This uses only parity,
not any assumption about distinct scales.

## 4. Global bound

At most an initial and a final singleton are necessary in parsing a path
into pairs beginning with a regular step and triples whose first two
steps are regular. Skip an initial exception if present. Each run of
regular steps ending just before an exception can be paired off, reserving
the last regular step for the exception if the run has odd length, or
the last two for a triple if it has even length. Pair the remaining
terminal run, leaving at most one step. By (1), (3), and (4), the
corresponding exponents are 3, 7, and 18. As $18^2\le7^3$, an exponent
$h$ satisfying $W_{\rm end}\le W_{\rm start}^h$ can be taken with
$h^2\le (9/7)^2 7^t< 2\cdot 7^t$. Since $n\le3^r V_{\rm end}\le W_{\rm end}$
and $W_{\rm start}=100L$, the conclusion follows from $h\le 2\cdot7^{\lceil t/2\rceil}$.

The [formal theorem](proofs/Ordowski224ScaleHeight.lean) derives the quotient assumptions from the original divisibility, constructs this path using [the count identities](proofs/Ordowski224ScaleCounts.lean), and applies the [walk estimate](proofs/Ordowski224ScaleWalk.lean). The [source comparison](SOURCES.md) explains the preceding single-scale approach and the limits of this result.
