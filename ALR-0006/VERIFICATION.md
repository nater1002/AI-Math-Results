# Verification and reproduction

`proofs/Ordowski224Quotient1786.lean` proves the exact exclusion at 1786. `proofs/Ordowski224AnchorQuotients.lean` proves the additional quotient exclusions, the cutoff at 9,371, and the quotient-1822 reduction at 4,076. `proofs/Ordowski224LastPrimeWindow.lean` checks the inversion inequalities for a single last prime and the joint bound for the last two. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for the main theorems. Lean checks the exact Pell proofs including every seed and orbit index. It uses the original finite-set square count for the conclusions about $A(n)$.

Use Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Python 3.12, SymPy 1.14.0, GCC 14.2 and GMP 6.3.0. Set `MATHLIB_CHECKOUT` to an existing checkout with the imported modules built. Run from the result directory. In the private lab use the repository root and the two TSV files in `checkpoints/ordowski224-quotient1822/`.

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
      Ordowski224PellModular Ordowski224PowerRatio Ordowski224 Ordowski224PairedDensity \
      Ordowski224FiveWithThree Ordowski224Quotient1786 Ordowski224AnchorQuotients \
      Ordowski224LastPrimeWindow Ordowski224AlignedDivisors Ordowski224Quotient1822Guard; do
      lean --root="$1/proofs" -DwarningAsError=true -o "$2/$module.olean" "$1/proofs/$module.lean"
    done' bash "$repo" "$tmp")
python3 experiments/ordowski224_quotient1786_orbits.py
python3 experiments/ordowski224_quotient1822_upper.py
python3 experiments/ordowski224_quotient1822.py
python3 experiments/ordowski224_quotient1822_factor_sieve.py 4000 4722
~~~

Across the four quotients the replay checks 112 contiguous bands and 9,500 coefficient values with exact integer arithmetic. The band method and the separate SymPy LMM method agree on 26 seeds. A modular scan checks the complete cycles, with the return verified separately by repeated squaring. The quotient endpoints at 9,371 agree for rational and cross-product comparisons. Lean verifies its own coefficient, periodic and endpoint checks, with no dependency on Python or SymPy.

The quotient-1822 count-divisor proof adds 47 exact bands and 4,161 coefficient values, with six seeds reproduced by both algorithms. The Python replay checks the disjoint residue-index masks and independently evaluates the two exponent classes modulo 22. Lean verifies the same implications from the original square count with the three standard axioms listed above.

The prime-factor script independently checks the quotient endpoints through rational arithmetic and integer cross-products. For each of 41 discriminant-admissible primes in the replay interval, it compares complete modular cycles with tests using powers in the residue ring. Both retain 17 primes. Lean directly checks the seven stated prime exclusions, including 4691, which is the only excluded prime from this sieve used to close $[4673,4687)$. The same script replays the count-divisor obstruction at 4561 and checks the exact count at $4657^2$ by valuation slices.

The second Python script verifies the L2 extension. It checks the quotient and prime bounds, then compares an exponent split using rational product bounds with a direct exponent search using integer cross-products and valuation slices. Both find 43 admissible primes and 6,113 possible tuples after the asymptotic bound, with zero survivors after checking all exponent families. This extension has no Lean certificate yet.

The following replay covers the new bands. It uses both compiled routes and checks all rounded survivors using exact Python fractions and integer arithmetic. The completed ranges are stored in `windows.tsv` and `inversion.tsv`. The larger shards take several minutes. Regenerated candidate streams are temporary.

~~~bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra -Werror experiments/ordowski224_quotient1822_windows.cpp \
  -lgmpxx -lgmp -o "$tmp/windows"
g++ -std=c++20 -O3 -Wall -Wextra -Werror experiments/ordowski224_quotient1822_inverse.cpp \
  -lgmpxx -lgmp -o "$tmp/invert"
while IFS=$'\t' read -r start stop rest; do
  "$tmp/windows" "$start" "$stop" prefix
  "$tmp/windows" "$start" "$stop" tuple
done < <(tail -n +2 windows.tsv)
while IFS=$'\t' read -r start stop rest; do
  "$tmp/invert" "$start" "$stop" inverse > "$tmp/inverse-$start.tsv"
  "$tmp/invert" "$start" "$stop" ordered > "$tmp/ordered-$start.tsv"
done < <(tail -n +2 inversion.tsv)
diff -u <(sed '$d' "$tmp/inverse-4673.tsv" | LC_ALL=C sort -u) \
  <(sed '$d' "$tmp/ordered-4673.tsv" | LC_ALL=C sort -u)
first=$(awk 'NR == 2 { print $1 }' inversion.tsv)
python3 experiments/ordowski224_quotient1822_residual.py --span "$first" 6918 \
  "$tmp"/inverse-*.tsv "$tmp"/ordered-*.tsv
~~~

[L3 proof](PROOF.md) · [9,200 extension](PROOF-9200.md) · [Ordered windows](PROOF-WINDOWS.md) · [Last-prime inversion](PROOF-INVERSE.md) · [Sources](SOURCES.md)
