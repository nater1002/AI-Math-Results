# A height-free kernel proof for quotient 337

**Theorem (L3).** Let $p<q<r<s$ be primes, $p\ne2$, and $a,c,d\ge2$. For $n=p^a q r^c s^d$, the equality
$$n^2-1=337\,A(n)(A(n)-1)$$
is impossible. Here $A(n)$ is the cardinality of the image of squaring in $\mathbb Z/n\mathbb Z$, including zero, as defined by `Ordowski224.residueCount`. The generated theorem is `GeneratedModular.quotient337_exclusion`. Its hypotheses contain the prime factorization and quotient equation. The kernel derives the prime cutoffs and verifies every orbit for this quotient. The three- and four-prime classification as a whole remains L2. The unrestricted Ordowski conjecture remains open.

## Exact prime cutoffs

For an odd prime $t$ and $e\ge2$, write $\rho(t,e)=t^e/(2A(t^e))$. The prime-power count gives $1<\rho(t,e)<1+1/t$, $2A(t^e)\ge t^2-t+2$, and the lower bound $(t+1)t^3/(t^4+2t+1)\le\rho(t,e)$ for $e\ge3$. Set $U=16\rho(p,a)$, $T=Uq/(q+1)$, $R=\rho(r,c)$, $S=\rho(s,d)$, and $A=A(n)$. Multiplicativity gives $n/A=TRS$. The quotient lies strictly between $(n/A)^2$ and $\big((n/A)(1+1/(2(A-1)))\big)^2$. From $A\ge2A(s^d)$ one gets $2(A-1)\ge s^2$. Since $s\ge r+2$,
$$S\left(1+\frac1{2(A-1)}\right)\le (1+1/s)(1+1/s^2)\le 1+\frac1{s-2}\le 1+\frac1r.$$
In particular $T^2<337<(T(1+1/r)^2)^2\le (U(1+1/q))^2$.

The last upper bound rules out $p\ge15$ by comparing it to $256(1+1/15)^4<337$. For $p=3,5$, $a=2$ gives $U=18,200/11$ respectively. For $a\ge3$, $U\ge216/11,1000/53$ respectively, and the lower window gives $q\le14,35$. For the remaining $p$ values the upper bound $U\le16(1+1/p)$ suffices. Substituting the first excluded integer into the monotone upper window proves the following $q$-bounds.

| $p$ | 3 | 5 | 7 | 11 | 13 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum $q$ | 50 | 103 | 254 | 19 | 15 |

Only $(3,19),(3,31),(5,61)$ require a third-prime check. The $q$-bounds for $a\ge3$ force $a=2$ in these cases, so $T$ equals $171/10,279/16,6100/341$ respectively. Evaluating the upper window $(T(1+1/r)^2)^2$ at $r=28,39,77$ gives an upper bound of at most 337 in each case. Thus the respective $r$-caps are 27, 38 and 76. The other rows have no imposed bound on $r$. Lean proves these inequalities over the rationals. [Power ratios](../proofs/Ordowski224PowerRatio.lean) · [Ordered windows](../proofs/Ordowski224SecondSimpleWindows.lean) · [Exact cutoffs](../proofs/Ordowski224Quotient337.lean)

## Modular orbit certificate

The substitution $x=2n,\ y=2A-1$ gives $x^2-337y^2=4-337$. As in the [denominator-band certificate](ordowski224-pell-bands.md), Lean checks that every positive solution is an iterate of one of six verified seeds. There are 38 bands. For an orbit modulus $m$, the integer advance $(x,y)\mapsto(ux+337vy,vx+uy)$ reduces to the same advance on the coordinates modulo $m$. A proposed period is verified by checking the return to the starting residue pair. Thus the guard values over a full period determine their truth at every nonnegative orbit index.

The factorization implies $p^2\mid x$ and $q\mid x$. Also $y\equiv q\bmod(q+1)$, from $2A(q)=q+1$ and multiplicativity. Every odd prime $\ell<q$ other than $p$ must fail to divide $x$. The remaining branches additionally require $r\mid x$. For each chosen guard, the checker verifies a full period and that every satisfying index lies in the supplied subset of phases modulo a common divisor of the periods. It checks that these subsets have empty intersection. This proves a contradiction for every iterate, including indices beyond any fixed height.

Lean constructs all 90 prime pairs, checks all six seeds for each pair, and verifies the required third-prime domain in every branch. There are 532 exclusions before inspecting $r$. The remaining eight seed/pair combinations, drawn from the three pairs above, give 16 third-prime branches. The certificate uses 2,418 modular state visits, counting visits separately across checks. The largest total number of visits for an individual obstruction is 74. The [checkpoint](../checkpoints/ordowski224-pell-modular/quotient337.tsv) records these counts. The earlier bounded result provides an additional comparison over its 415 positive points at $K=337$. The new proof uses a different terminal obstruction and needs neither the previous height nor its external prime-prefix table. [Modular checker](../proofs/Ordowski224PellModular.lean)

## Reproduce

Use Lean 4.36.0, the pinned Mathlib revision, and Python with SymPy as described in the [verification report](../VERIFICATION.md). In the private lab, source `scripts/activate.sh` and set `MATHLIB_CHECKOUT` to the existing `.lab/mathlib` checkout. In a public replay use the prepared checkout at the pinned revision. The Python generator proposes data. Lean checks the seed and modular certificates with `decide +kernel`. The final theorem's `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

~~~bash
set -euo pipefail
repo="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
(cd "$MATHLIB_CHECKOUT" &&
  lake env bash -c 'set -e
    export LEAN_PATH="$2:$LEAN_PATH"
    for module in Ordowski224Pell Ordowski224PellCertificate Ordowski224Corner \
        Ordowski224PrimePower Ordowski224PellBands Ordowski224PellApplication \
        Ordowski224 Ordowski224PellModular Ordowski224PowerRatio Ordowski224Quotient337 \
        Ordowski224SecondSimpleWindows; do
      lean --root="$1/proofs" -DwarningAsError=true -o "$2/$module.olean" "$1/proofs/$module.lean"
    done' bash "$repo" "$tmp")
python3 experiments/ordowski224_first_third_power.py --first-k 337 --stop-k 338 --orbit-seeds |
  python3 experiments/ordowski224_pell_modular_certificate.py --coarse-337 > "$tmp/Pell337.lean"
(cd "$MATHLIB_CHECKOUT" &&
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
    lean -DwarningAsError=true "$2"' bash "$tmp" "$tmp/Pell337.lean")
~~~

The other three quotients in the earlier bounded result retain their existing height and prime-row hypotheses. [Prior work and review status](../references/ordowski224.md)
