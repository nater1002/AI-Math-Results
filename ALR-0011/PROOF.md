# Proof

For each row i and output prime q put w(i,q)=v_q(xᵢ)log q. The total weight is Wᵢ=log xᵢ and the largest weight Mᵢ=max_q w(i,q). For a Boolean column cut, the height of a row selection is the sum of its column mismatches. In a selected column all missing contributions have the same sign, and in an unselected column all extra contributions have the same sign. Thus no cancellation occurs. The optimal row selection is independently the smaller of the two side masses in each row. The corresponding minimum is exactly the sum of these smaller masses.

The upper bound follows since the larger side includes at least the weight Mᵢ, or is no smaller than the side containing it. Its complementary smaller mass is at most Wᵢ−Mᵢ.

For the lower bound, average over all independent uniform Boolean column signs ε_q, sharing the same column sign across every row. The smaller side mass is (Wᵢ−|Σ_q w(i,q)ε_q|)/2. The second moment of the signed sum is Σ_q w(i,q)²≤WᵢMᵢ. By Cauchy–Schwarz and the arithmetic–geometric mean inequality, the expected absolute value is at most (Wᵢ+Mᵢ)/2. Consequently the expected smaller side mass is at least (Wᵢ−Mᵢ)/4. Sum over all rows and compare the average to the largest actual cut; this proves D≥J/4 with a single cut simultaneously valid against every row selection.

For integer rows, the exact gcd-reduced height equals the weighted sum of absolute valuation discrepancies. The Lean source checks this identification and the full finite inequality. No assumptions on the interaction of different rows' supports are made. The statement does not identify a particular prescribed sign share as a lower-bound witness.

[Formal proof](proofs/OutputCutMinimax.lean).
