# ALR-0001 verification and reproduction

Review completed 2026-12-02. Both statements meet L2 as computer-assisted proofs. The original conjecture is open. Lean checks the algebraic ingredients listed below. The two complete case statements await end-to-end Lean formalization. The mathematical coverage arguments and the executable checks below supply the remaining proof steps. Review was performed by AI and is available for independent human review.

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

## Reproduce from this result directory

The verified environment used x86-64 Linux, Python 3.12.14, GCC 14.2.0 with C++17, GMP 6.3.0, Lean 4.36.0, and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Python verifiers require only the standard library. The following commands are for Bash. Put `MATHLIB_CHECKOUT` in the environment before the Lean part and make the above Mathlib revision's imports available.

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

| Run | Main counts | Result |
| --- | --- | --- |
| Three factors, primary | 7,984 exact pair cells, 9,841 finite windows | Zero candidates, zero unresolved |
| Three factors, alternate | 9,240 exact pair cells, 10,906 finite windows | Zero candidates, zero unresolved |
| Four factors, primary | 39,239 cells, 7,247,770 quadratic tests | Zero ordered odd integer roots |
| Four factors, alternate | 39,277 cells, 6,827,365 quadratic tests | Zero ordered odd integer roots |
| Four factors, independent generator | 39,335 cells, 6,827,388 quadratic tests | Zero ordered odd integer roots |
| Four factors with repeated largest prime, primary | 18,374 cells, 812 candidates after the mod-$s$ filter | Zero surviving exponents |
| Four factors with repeated largest prime, alternate | Same 18,374 cells, 812 exact quadratic tests | Zero integer witnesses |
| Lean | Thirteen declarations, only `propext`, `Classical.choice`, `Quot.sound` | Kernel check passed |

The three-factor verified first-prime bound is $p<385$ and the middle-prime bound is $q<64{,}513$. The four-factor primary bounds are $p<2{,}041$, $q<301{,}317$, and $r<4{,}356{,}721{,}044$. The alternate and independent runs use different safe ranges. See the proofs for why each case supports the unbounded theorem statement.
