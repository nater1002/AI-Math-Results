# ALR-0001 verification and reproduction

The original release was reviewed on 2026-12-02. The complete three- and four-prime classification uses L2 computer-assisted proofs. Version 1.11.0 adds a scoped L3 theorem for quotient 337, detailed below. The full classification awaits end-to-end Lean formalization, and the original conjecture remains open. AI conducted the mathematical and computational review. Independent human review and peer review remain pending.

## Coverage and arithmetic review

- **Statement and square counts.** For each $n>1$, zero and one are two distinct residues, so converting the congruence to an integral positive quotient changes no case. Multiplicativity follows by the Chinese remainder theorem on square residue sets. At a prime power, valuation slices are disjoint and the unit squaring kernel has size two for odd primes. The even case follows by parity. The arguments use exactly the factor counts and exponent restrictions stated in the bilingual reports.
- **Three factors.** A strict rational quotient bound restricts $K$. As a lower prime bound grows, the admissible quotient interval only shrinks and the square-quotient exclusion only strengthens. A verified cutoff therefore rules out the whole prime tail. Each exponent split is disjoint and covers its parent tail. The last-prime intervals use the strict bounds in the proof, including the endpoint where a limiting ratio equals $K$. A positive root, lower-end equality, or upper-end equality is retained exactly when the strict inequalities require it. The affine power obstruction leaves a finite valuation bound. Both runs terminate with zero unresolved cells. A resource cap alone cannot certify a branch.
- **Alternate three-factor terminal test.** For $x=p^e$, put $v=2(p+1)$, $c=c_{p,e}$, $B=A(m)$, and $T=Bc$. The scaled original equation has the form $a x^2-b x-C=0$, where $a=(mv)^2-K(Bp)^2$, $b=KBp(2T-v)>0$, and $C=v^2+KT(T-v)>0$. It has no positive root if $a\le0$ and exactly one otherwise. The alternate run checks this root for integrality, then divides by $p$ to test the exponent and parity. This terminal calculation avoids the valuation test. The runs share the high-level coverage argument, Python prime sieve, and some interval routines.
- **Four squarefree factors.** The strict lower bound for $K$ and the limiting upper bound cover all prime prefixes. For a fixed $p,q,K$, the remaining interval for $r$ is half-open. The strict leading-coefficient condition removes all $r$ for which the last-factor quadratic has no positive root. The sieve tests only necessary congruences and enumerates every lifted class that survives. Its wheel omissions are checked separately. Every surviving $r$ is sent to GMP, which checks the unique positive root and tests integrality, oddness, and order. No upper limit on the last prime $s$ is imposed. The reported quadratic count measures the tests after pruning, so it can differ across sound runs.
- **Independent four-factor cell generation.** The separate generator uses trial division, a separate mod-$p^2$ test, and closed-form bounds. With $t$ primes still unassigned, let $D=(2^t m)^2$ and $g=D-KB^2$ for the current prefix. If $g\le0$, the limiting upper bound excludes $K$. Otherwise for each next prime at least $L$, Bernoulli's inequality bounds the squared product ratio from below by $D(1-2t/(L+1))/B^2$. This excludes $L\ge\lceil 2tD/g\rceil-1$. For each third-prime interval the leading coefficient is positive precisely above the positive root of $(16m^2-KB^2)r^2-2KB^2r-KB^2=0$. Taking its exact floor by integer square root enforces the strict lower endpoint. This generator has no production Python imports. It shares the mathematical conditions and the C++ backend with the other runs.
- **Exact arithmetic.** Python integers and rational fractions are exact. The C++ verifier uses GMP for every polynomial coefficient and square root. In the machine-word layer, $p,q<10^6$, residue products are reduced at moduli at most 59, and accepted interval endpoints are at most $10^{18}$ with wheel strides at most $4\times10^6$. These bounds and the observed counter sizes fit the required unsigned word of at least 64 bits. There are no floating-point tolerances or random seeds.
- **Lean scope.** Lean checks the discriminant and affine obstructions, the first-power quadratic and two-prime product identity, the square-quotient bound, and both last-prime inequalities. The quotient and prime-power formulas connect these conditional algebraic results to the residue-count problem in the written proof. Prime enumeration, cutoff monotonicity, branch coverage, and the implementation of the verifiers remain outside Lean.

## Version 1.1.0 coverage review

The extension treats $n=pqrs^e$ with four increasing prime bases and every $e\ge2$. Together with the squarefree branch it establishes every $e\ge1$. The mixed first-power and higher-power window gives the strict bounds $L^2r^2/(r+1)^2<K<L^2$ with $L=4pq/A(pq)$. These bounds eliminate the entire first-, second-, and third-prime tails through rational cutoff tests. For each retained third prime, the strict window $\beta-2<s<\beta+2$ encloses every feasible last base. The dyadic implementation uses outward integer bounds with a GMP fallback and the alternate implementation uses the exact floor throughout. The positive affine constant bounds both parity tails on $e$, and the alternate verifier solves a quadratic in the unknown power instead. Neither computation assumes an upper cutoff on the original integer $n$ or on the exponent. [Full coverage argument](notes/ordowski224-largest-power.md)

The primary and alternate runs share the third-prime sieve, the mathematical bounds, and the necessary mod-$s$ condition. Their independent first-stage generators agreed byte-for-byte. The two last-window and terminal checks both returned zero witnesses. Six new lemmas passed the kernel, including the mixed bound, the Bernoulli cutoff and the affine tests. The proof uses the written finite reduction and the exact verifier, with full enumeration outside Lean.

## Version 1.2.0 coverage review

For the two interior positions the proof bounds the quotient and last prime, splits the exponent into both parities, and handles the exceptional prefix $3\cdot5^2\cdot7$ separately. The resulting bound $2A(n)-1<2^{7400}$ is independent of the prime-cell cutoffs used in the earlier direct calculations. The denominator bands cover each positive $y$ below that height once. A unimodular basis represents nonprimitive points as well as primitive ones. The coefficient bound is inclusive, and the square-root test retains both signs, with zero tested once. Signed division is exact and each recovered point is checked against its norm. The second enumerator uses SymPy's LMM representatives, normalizes both sign choices, and advances by the fundamental norm-one unit. It compares the complete point sets per quotient and also checks the primary list for duplicates. [Height derivation, enumerator and reconstruction proofs](notes/ordowski224-pell.md)

The searches use Python integers throughout. Both routes use the same bound, parity tests, prime-prefix checks and classification by the valuation of $q$. The second-position terminal computation recovers a pair from its sum and product. A separate implementation uses the valuation sum for the square count and bisects the decreasing function $r+T/r$. For the third position the main computation bisects a strictly increasing function at each eligible exponent. Its alternative enumerates the necessary residues of the two unknown primes, including zero, modulo each sieve prime. A remaining residue possibility would be reported separately as an inconclusive modular check. The recorded run excluded every third-position prefix by this additional test. A small direct search through $y=2048$ for all quotients checks the Pell enumerator, and positive factorization controls exercise both branches through exponent 25. [Primary implementation](experiments/ordowski224_pell.py) · [Alternate terminal tests](experiments/ordowski224_pell_cross.py)

| Quantity | Verification result |
| --- | --- |
| Nonsquare quotient values $5\le K\le255$ | 238, split into eight contiguous half-open shards |
| Positive Pell points | 558,303, with identical sets for each quotient |
| Eligible second- and third-position prefixes | 629 and 3,277, respectively |
| Reconstructions passing the terminal tests | 0 in each position |
| Exceptional $n=525s$, $s>7$ | 13 final-base candidates, all excluded |
| Independent direct third-position search | 14,619 prime-prefix cells, 22 completed native shards plus the small-prime checks, zero survivors |
| Separate direct second-position check | 20,709,672 prime entries for $r<100{,}000$, zero survivors |
| Relaxed interior repeat check | 750 second-position and 4,884 third-position prefixes, zero unresolved |
| Smallest-prime repeat | 432 quotients, 834,116 points, 507 terminal exclusions, zero survivors and zero unresolved |
| Relaxed smallest-prime repeat check | Identical point count, 341 relaxed prefixes, zero unresolved |
| Additional Lean declarations | Two second-position, seven third-position, four Pell, six residue-count and boundary, and one smallest-position declaration, using only standard axioms |

The direct third-position search and the Pell search use different enumeration domains. The Pell search supplies complete coverage for the second position beyond the direct run. The [Pell shard counts](checkpoints/ordowski224-pell/full-range.tsv), [direct third-position counts](checkpoints/ordowski224-third-power/full-range.tsv) and [proof of the direct bounds](notes/ordowski224-third-power.md) give the inputs and outputs for these comparisons.

For the smallest repeat, the quotient bound increases to 455. The strict ratio bounds give an exact finite check of 13,284 parity thresholds, including composite values for the smallest base. This gives a uniform bound on the next prime. The higher-power parity bounds and adjacent-endpoint argument then yield $2A(n)-1<2^{6800}$. All seven quotient shards independently compare the point sets with unit orbits. The relaxed check uses a separately generated prime list, every bounded divisor pair, and a strict cubic upper window for the second prime. The repeated prime count is also computed by its square-unit sum. [Smallest-position proof](notes/ordowski224-smallest-power.md) · [Shard counts](checkpoints/ordowski224-smallest-power/full-range.tsv)

The formal boundary proof starts from the finite set of squares and establishes the congruence exclusion for $n=525s$ for every prime $s>7$. It uses the general result that $(s+1)/2$ divides the core modulus squared minus one. Neither those Lean facts nor the Pell lemmas run the full enumeration. [Lean boundary proof](proofs/Ordowski224Corner.lean)

## Version 1.3.0 coverage review

For $n=pqr^e s^f$ with $e,f\ge2$, the higher-power window at $s$ bounds the quotient below 256 and the first three bases. To bound $s$, compare the limiting squared scale with $K$. If the limit is higher, first cap $r^{e+1}$, then use its exact rational scale. If the limit is lower, use the limiting scale directly. Each comparison has an integral margin after clearing denominators because the quotient is nonsquare. Once all four prime bases are bounded, the paired correction forces at least one of the two prime powers below $2^{2360}$. Fixing that power gives the bound $2^{7080}$ on the other. This yields $2A(n)-1<2^{9470}$.

The main and orbit searches agree on 714,453 positive points, 587 eligible prefixes, and zero unresolved cases. For every retained prefix the proved bound on the third prime is at most 1,149, within the trial cap of 4,096. The relaxed search uses a separate prime list, a radical-free bound on the second prime and all ordered bounded divisor pairs. It checks 625 prefixes, of which one allows a repeated third prime before the count condition. The repeated-prime square-unit sum rules out that last entry. The relaxed and orbit methods share the SymPy norm-class implementation. The main method instead uses denominator bands. The Lean checks cover the paired correction and the affine last-base identity. [Proof and exact replay](notes/ordowski224-two-largest.md)

## Version 1.4.0 coverage review

The new case is $n=p^e q r^f s$ for increasing primes and $e,f\ge2$. After excluding even moduli and square quotients, the main reduction checks the first two primes, the 432 nonsquare quotients and both parities of the first exponent. It uses the largest eligible rational scale in each prime-prefix and parity cell and the strict third-prime quotient window. The radical and bisection calculations agree on 34,639 cells and give $r\le6234652178$ and limiting numerator $N<2^{59}$. The adjacent-integer argument excludes the joint high-exponent tail. Fixing the smaller power in the remaining branches gives an exact uniform bound $2A(n)-1<2^{9512}$.

The two full GMP executions use different norm-point enumerators. The denominator-band execution computes the continued fractions directly. The orbit execution verifies the norm-one unit and seed invariants and uses SymPy 1.14.0 for the generalized Pell seed classes. Both give the same count and modular coordinate sums per quotient. They share the primality table and the prefix checks. At the complete refined height there are 1,166,702 positive points, three eligible prefixes and zero unresolved candidates. The new Lean checks cover the paired correction bound, the ordered third-prime window and the Pell coefficient update. The numerical coverage and the combined exclusion remain outside Lean. [Detailed proof and replay](notes/ordowski224-first-third-power.md) · [Complete shard receipt](checkpoints/ordowski224-first-third-power/full-range.tsv)

## Version 1.5.0 coverage review

For $n=pq^e r^f s$ with $e,f\ge2$, the scale inequality bounds $K<289$. The nonsquare quotient, ordered prime windows, and exact inversion in each second-prime exponent parity give 15,777 prefix cells and $r\le43905261$. Two independent inversions of the third-prime window agree. The bound $N<2^{50}$ and the adjacent-endpoint lemma eliminate the high-exponent tail, giving $2A(n)-1<2^{8021}$. The two norm-point enumerations agree on counts and modular coordinate sums for 670,223 points over 270 nonsquare quotients, with zero candidates reaching the third-prime trial and zero unresolved. A separate full Python replay uses prime-product gcds and the square-unit count at the repeated second prime, also finding zero qualifying prefixes. Lean proves the scale inequality used in the quotient bound. The full reduction and executable search remain outside Lean. [Proof and reproduction](notes/ordowski224-second-third-power.md) · [Complete calculation receipt](checkpoints/ordowski224-second-third-power/full-range.tsv)

## Version 1.6.0 coverage review

For $n=p^e q^f r s$ with $e,f\ge2$, the first-power windows give a quotient below 656. The two-sided second-prime cutoff handles both parities and each side of the strict squared comparison. The third-prime bound separates the joint high-exponent region from branches with one fixed smaller power. This yields 74,034 feasible prime-prefix cells and a bound $N<2^{70}$. The irrational-endpoint argument then gives $2A(n)-1<2^{10853}$. The two Pell methods cover 1,787,147 positive points over 628 nonsquare quotients, with equal counts and modular coordinate sums per quotient. The independent Python prime-prefix check uses prime-product gcds and square-unit sums and agrees on the point total and absence of qualifying prefixes. The two GMP routes use discriminants and monotone inverse search for the last two first-power factors. Zero candidates reach that terminal test, and its ordered-factor checks are separately tested on positive and negative examples. The finite computation remains outside Lean. [Proof and reproduction](notes/ordowski224-first-second-power.md) · [Eight completed shards](checkpoints/ordowski224-first-second-power/full-range.tsv)

## Version 1.7.0 coverage review

For $n=p^e q r s^f$ with $e,f\ge2$, compose the higher-power window at $s$ with the first power at $r$. This bounds the quotient and gives a strict interval for the two rational scales $T$ and $S$. The limit of $S$ splits the third-prime range at the exact floor of an irrational endpoint. Below the split, the limiting scale bounds $s$. Above it, only finitely many first-prime powers can satisfy $S^2<K$. The radical and bisection computations agree on 35,939 third-prime cells and 41,727 fixed powers. For all four fixed bases the integral quotient gap then bounds both repeated exponents and gives $2A(n)-1<2^{1387}$.

Two exact GMP runs agree on counts and modular coordinate sums per quotient, covering 170,221 points at 432 nonsquare quotients. An independent Python check uses prime-product gcds and the square-unit count and agrees on the total and zero qualifying prefixes. The last-prime affine inversion has separate positive and negative checks. Lean verifies the mixed window and the integral upper-gap inequality. The finite reduction and computation are outside Lean. [Proof and reproduction](notes/ordowski224-first-last-power.md) · [Complete receipt](checkpoints/ordowski224-first-last-power/full-range.tsv)

For $n=pq^e r s^f$ with $e,f\ge2$, the first-power scale and $q>p$ give $K<256$. Inverting the two sides of that scale bounds $q$. The shared largest-two window then gives 14,581 third-prime cells and 8,085 fixed powers, with the integer-square-root and bisection methods in agreement. The same quotient-gap argument gives $2A(n)-1<2^{1191}$. Both Pell generators and a separate Python replay cover 89,939 points over 238 nonsquare quotients and exclude the same two prefixes by checking all admissible third primes. The computation reports zero unresolved candidates. Together these two new cases complete all six placements of two repeated primes. [Proof and reproduction](notes/ordowski224-second-last-power.md) · [Complete receipt](checkpoints/ordowski224-second-last-power/full-range.tsv)

## Version 1.8.0 coverage review

For $n=p^e q^f r^g s$ with $e,f,g\ge2$, the ordered quotient windows bound the three repeated bases. The complete prefix table is identical under the integer-square-root and bisection inversions. It has 48,431 rows, with $K$ taking 153 nonsquare values. The adjacent-endpoint argument applies at each stage to the powers still unfixed and gives the global height $2A(n)-1<2^{83963}$. Both enumerators agree on the count and coordinate sums modulo $2^{64}$ for each eligible quotient, accounting for 3,018,348 positive Pell points and zero qualifying prefixes. Lean checks the normalized ratio at the third prime and the bound on the product of the three power corrections. The complete proof uses exact enumeration outside Lean. [Proof and reproduction](notes/ordowski224-first-three-power.md) · [Complete receipt](checkpoints/ordowski224-first-three-power/full-range.tsv)

The relaxed replay uses the same 153 quotients, the global first- and second-prime caps, and the geometric square-unit count. It removes the finer per-prefix table bounds while selecting the divisors and reaches the same zero-prefix conclusion.

For $n=pq^e r^f s^g$ with $e,f,g\ge2$, the ordered windows give sextic, quartic and quadratic prime cutoffs. Integer-square-root inversion and checked adjacent endpoints agree on 19,305,811 fourth-prime cells and the same maxima. The three-power integral quotient gap gives $2A(n)-1<2^{3248}$. The two Pell methods agree per quotient, covering 86,886 points at 102 quotients. The independent prime-product and square-unit Python replay checks the same domain using the global first- and second-prime caps. All runs give zero qualifying prefixes. Lean checks the supporting product and quotient-gap bounds. [Proof and reproduction](notes/ordowski224-largest-three-power.md) · [Complete receipt](checkpoints/ordowski224-largest-three-power/full-range.tsv)

## Version 1.9.0 coverage review

The ordered quotient windows and exact third-prime splitting bound every remaining four-prime placement. The full prime-prefix tables match under integer square root and radical-free bisection. In the three placements, the two Pell generators agree per quotient on counts and modular coordinate sums over 107,234, 131,099 and 702,632 positive norm points. A separate Python replay independently extracts prime factors and checks residue counts and strict endpoints. All 64 prefixes retained for the second-prime first-power case lack a third-prime divisor within their caps. The full computer-assisted classification now covers all sixteen patterns. [Proof and commands](notes/ordowski224-final-four.md) · [Sharded receipt](checkpoints/ordowski224-final-four/full-range.tsv)

The Lean kernel checks the original finite-set odd-prime-power formula, divisibility-to-Pell equivalence, and the coverage and soundness theorems for a seed and height-shard checker. Two height shards at $K=5$ are checked from an explicit seed. The classification enumerations and the coverage of the infinite prime-and-exponent families remain outside Lean. [Verification scope and generated sample](notes/ordowski224-pell-certificate.md)

## Version 1.10.0 coverage review

Lean checks the denominator band chain, integral coordinate search and exact seed coverage, then proves equivalence between the finite orbit scan and the norm equation in the specified height interval. The actual three-repeat placement with first-power second prime has four kernel-checked quotients at height $1\le y<2^{4272}$. The counts are 779, 1,103, 415 and 815, and the checker also establishes distinctness and verifies the terminal exclusion using 148 externally derived prime-bound rows. The conditional exclusion is over the original finite-set square count. Applying the bounds and row membership to every counterexample remains part of the L2 classification proof. [Compact certificates, limitations, and replay](notes/ordowski224-pell-bands.md)

## Height-free check for quotient 337

The generated theorem proves the original quotient equation impossible for odd $n=p^a q r^c s^d$, ordered prime factors and $a,c,d\ge2$. It derives the exact $p,q,r$ ranges from the square-count formula using rational inequalities. The kernel verifies the six positive orbit seeds, all 90 first-prime pairs and all 16 necessary third-prime branches. It checks 2,418 modular state visits, proving the modular obstruction on the entire orbit from each seed. The generator supplies only certificate data. Lean checks the final result using `propext`, `Classical.choice` and `Quot.sound`, so this statement is L3. The other three quotients retain their bounded certificates, and the overall L2 classification is unchanged. [Proof and replay](notes/ordowski224-pell-modular.md) · [Checkpoint](checkpoints/ordowski224-pell-modular/quotient337.tsv)

## Reproduce from this result directory

The verified environment used x86-64 Linux, Python 3.12.14, GCC 14.2.0 with C++17, GMP 6.3.0, Lean 4.36.0, and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The independent Pell-orbit check uses SymPy 1.14.0. The main Pell enumerator and the previous Python verifiers use the standard library. The following commands are for Bash. Put `MATHLIB_CHECKOUT` in the environment before the Lean part and make the above Mathlib revision's imports available.

```bash
set -euo pipefail
python3 experiments/ordowski224.py
python3 experiments/ordowski224.py --cross-check --exponent-cut 4 --window-limit 64
ordowski_run=$(mktemp -d)
trap 'rm -rf -- "$ordowski_run"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_squarefree4.cpp \
  -lgmpxx -lgmp -o "$ordowski_run/check4"
python3 experiments/ordowski224_squarefree4.py | "$ordowski_run/check4"
python3 experiments/ordowski224_squarefree4.py --cross-check | "$ordowski_run/check4" --cross-check
python3 experiments/ordowski224_squarefree4_independent.py | "$ordowski_run/check4" --cross-check
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/ordowski224_largest_power.cpp \
  -lgmpxx -lgmp -o "$ordowski_run/check-power"
python3 experiments/ordowski224_largest_power.py > "$ordowski_run/cells"
python3 experiments/ordowski224_largest_power.py --cross-check > "$ordowski_run/cells-cross"
cmp "$ordowski_run/cells" "$ordowski_run/cells-cross"
"$ordowski_run/check-power" < "$ordowski_run/cells"
"$ordowski_run/check-power" --cross-check < "$ordowski_run/cells-cross"
ordowski_root="$PWD"
(cd "$MATHLIB_CHECKOUT" && lake env lean -DwarningAsError=true "$ordowski_root/proofs/Ordowski224.lean")
(cd "$MATHLIB_CHECKOUT" && lake env lean -DwarningAsError=true "$ordowski_root/proofs/Ordowski224LargestPower.lean")
```

Replay the three new exponent placements from the same result directory in Bash with the dependencies above.

```bash
set -euo pipefail
python3 experiments/ordowski224_pell.py --self-check
python3 experiments/ordowski224_pell.py --cross-check --check-endpoints --bits 7400
python3 experiments/ordowski224_pell_independent.py --self-check
python3 experiments/ordowski224_pell_independent.py
python3 experiments/ordowski224_smallest_power.py --check-bounds
python3 experiments/ordowski224_smallest_power.py --self-check
python3 experiments/ordowski224_smallest_power.py --bits 6800 --p-cap 2046 \
  --q-cap 1604277 --trial-cap 1604277 --cross-check
python3 experiments/ordowski224_smallest_power.py --bits 6800 --p-cap 2046 \
  --q-cap 1604277 --relaxed-prefixes
ordowski_root="$PWD"
for file in Ordowski224SecondPower Ordowski224ThirdPower Ordowski224Pell \
  Ordowski224Corner Ordowski224SmallestPower; do
  (cd "$MATHLIB_CHECKOUT" && lake env lean -DwarningAsError=true "$ordowski_root/proofs/$file.lean")
done
```

The Python command can be sharded with `--first-k START --stop-k STOP`. Use the endpoints in the Pell receipt and compare the point and prefix counts. Running each shard separately repeats the same 13 exceptional checks in each shard. They cover 13 distinct cases in total.

| Run | Main counts | Result |
| --- | --- | --- |
| Three factors, primary | 7,984 exact pair cells, 9,841 finite windows | Zero candidates, zero unresolved |
| Three factors, alternate | 9,240 exact pair cells, 10,906 finite windows | Zero candidates, zero unresolved |
| Four factors, primary | 39,239 cells, 7,247,770 quadratic tests | Zero ordered odd integer roots |
| Four factors, alternate | 39,277 cells, 6,827,365 quadratic tests | Zero ordered odd integer roots |
| Four factors, independent generator | 39,335 cells, 6,827,388 quadratic tests | Zero ordered odd integer roots |
| Four factors with repeated largest prime, primary | 18,374 cells, 812 candidates after the mod-$s$ filter | Zero surviving exponents |
| Four factors with repeated largest prime, alternate | Same 18,374 cells, 812 exact quadratic tests | Zero integer witnesses |
| Lean in v1.1.0 | Thirteen declarations, only `propext`, `Classical.choice`, `Quot.sound` | Kernel check passed |

The three-factor verified first-prime bound is $p<385$ and the middle-prime bound is $q<64{,}513$. The four-factor primary bounds are $p<2{,}041$, $q<301{,}317$, and $r<4{,}356{,}721{,}044$. The alternate and independent runs use different safe ranges. See the proofs for why each case supports the unbounded theorem statement.

For the square-count proof imports, make Mathlib.Data.ZMod.Basic and Mathlib.Algebra.Field.ZMod available at the pinned revision. The direct third-position C++ replay and the earlier second-position spot checks are in their respective notes.

Replay the two-repeat case with the same dependency versions.

~~~bash
python3 experiments/ordowski224_two_largest.py --self-check
python3 experiments/ordowski224_two_largest.py --bits 9470
python3 experiments/ordowski224_two_largest.py --bits 9470 --orbits
python3 experiments/ordowski224_two_largest.py --bits 9470 --relaxed-prefixes
ordowski_root="$PWD"
(cd "$MATHLIB_CHECKOUT" && lake env lean -DwarningAsError=true "$ordowski_root/proofs/Ordowski224TwoLargest.lean")
~~~
