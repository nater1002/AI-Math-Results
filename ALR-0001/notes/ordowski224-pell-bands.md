# Kernel certificates for four Pell quotients

The [denominator-band checker](../proofs/Ordowski224PellBands.lean) verifies the complete positive solution set of $x^2-Ky^2=4-K$ in a height interval from compact seed data. It replaces the linear seed scan of the [first prototype](ordowski224-pell-certificate.md) with checked integer bands. The candidate generator can use continued fractions and SymPy's generalized Pell solver. The checker needs only the arithmetic properties of the bands and verifies all seeds independently.

## Seed coverage

For a checked norm-one unit $(u,v)$, every positive orbit seed satisfies $1\le y<u$. A band supplies the two columns $(P,Q),(P',Q')$ and an interval $[Q,H)$ with coefficient radius $B$. Lean checks the determinant has square one, the norm $D=P^2-KQ^2$ is nonzero, and
$$|D|(H-1)+(K-4)Q<P(B+1).$$
An integer point in this interval has coordinates $(x,y)=a(P,Q)+b(P',Q')$ with $|b|\le B$. The [integer band lemmas](../proofs/Ordowski224Pell.lean) give
$$(Da+Eb)^2=Kb^2+D(4-K),\qquad E=PP'-KQQ'.$$
The checker tries the two signs of the exact integer square root for every coefficient from $-B$ through $B$. For a true point one of these signs yields $Da+Eb$. Division by $D$ recovers the exact first coordinate $a$. Every proposed seed must meet the norm, positivity and inverse-boundary tests. A checked chain of half-open bands starts at $1$, ends at $u$, and has no gaps, so no seed can be omitted.

The verified seed coverage feeds the previous forward-orbit theorem. A check of $u^{\mathrm{fuel}}\ge \mathrm{hi}$ and the lower growth bound on $y$ certify the stopping index. The resulting theorem is an equivalence between membership in the computed list and the norm equation with positivity and the requested height interval.

## Actual four-prime checks

The four quotients below account for all 64 prefixes retained by the original second-prime first-power search. At each quotient the certificate covers the entire height $1\le y<2^{4272}$. The terminal sieve independently checks a weaker necessary divisibility condition on the full set, so it does not need to identify those 64 exact count-and-window survivors.

| Quotient $K$ | Bits of $u$ | Bands | Seeds | Generated points | Rows $(p,q,\mathrm{cap})$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 295 | 21 | 12 | 4 | 779 | 15 |
| 318 | 7 | 3 | 2 | 1,103 | 91 |
| 337 | 61 | 38 | 6 | 415 | 31 |
| 362 | 10 | 2 | 2 | 815 | 11 |

For a row $(p,q,\mathrm{cap})$ the checker excludes $2p^2\mid x$, $2q\mid x$, $2q^2\nmid x$ and $2r^2\mid x$ simultaneously, where $q<r\le\mathrm{cap}$, $r$ is odd and $\gcd(r,pq)=1$. The [application theorem](../proofs/Ordowski224PellApplication.lean) proves these conditions from $n=p^a q r^c s^d$ with increasing primes and $a,c\ge2$, using $x=2n$ and the original `residueCount`. The generated theorem accepts the quotient equality $n^2-1=K A(A-1)$, the height bound, the row membership hypothesis and the bound $r\le\mathrm{cap}$.

The row membership and height hypotheses refer to the external prime-range and height derivation in the [classification proof](ordowski224-final-four.md). The kernel checks the seed cover, the complete finite norm solution set, and the divisibility exclusion conditional on those hypotheses. The overall classification therefore remains L2. The proof terms use only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce

Use Lean and Mathlib at the [existing pinned versions](../README.md) and Python with SymPy. Set `MATHLIB_CHECKOUT`, and activate the environment if running from the private lab. The generator emits proof obligations with `decide +kernel`. The executable generator can propose incorrect data, but it cannot supply the equalities as trusted inputs.

~~~bash
set -euo pipefail
repo="$PWD"
tmp=$(mktemp -d)
(cd "$MATHLIB_CHECKOUT" &&
  lake env bash -c 'set -e
    export LEAN_PATH="$2:$LEAN_PATH"
    for module in Ordowski224Pell Ordowski224PellCertificate Ordowski224Corner \
        Ordowski224PrimePower Ordowski224PellBands Ordowski224PellApplication; do
      lean --root="$1/proofs" -DwarningAsError=true -o "$2/$module.olean" "$1/proofs/$module.lean"
    done' bash "$repo" "$tmp")
python3 experiments/ordowski224_final_four_bounds.py second --prefix-table > "$tmp/second.tsv"
for k in 295 318 337 362; do
  python3 experiments/ordowski224_first_third_power.py --first-k "$k" \
    --stop-k "$((k+1))" --orbit-seeds |
    python3 experiments/ordowski224_pell_band_certificate.py 4272 \
      --prefix-table "$tmp/second.tsv" > "$tmp/Pell$k.lean"
  (cd "$MATHLIB_CHECKOUT" &&
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
      lean -DwarningAsError=true "$2"' bash "$tmp" "$tmp/Pell$k.lean")
done
~~~

The [replay receipt](../checkpoints/ordowski224-pell-bands/second-quotients.tsv) records these four independent height jobs. Next, formalize the ordered windows and a compact verifier for the prefix tables, so the row membership hypothesis follows in Lean from the original factorization.
