import Ordowski224R3Assembly
import Ordowski224R3OneAggregate
import Ordowski224R3MultiAggregate

namespace Ordowski224
/-- Complete original finite-set square-residue exclusion at rank three.
All three exponent branches and the even case are checked in the imported modules.
See references/ordowski224-r3-external.md for prior-work attribution. -/
theorem three_prime_complete {n : ℕ} (hn : 1<n) (hcard : n.primeFactors.card=3) :
    ¬ residueCount n*(residueCount n-1) ∣ n^2-1 :=
  three_prime_complete_of_repeated R3ExtOne.one_repeated_excluded R3Ext.many_repeated_excluded hn hcard

#print axioms three_prime_complete
end Ordowski224
