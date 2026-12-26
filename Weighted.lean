/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Least
import Weighted.Capacity

/-!
The precise weight, qualification of the prime classes, and the final statements
for Bui–Naprienko–Pratt–Zaharescu (arXiv:2605.21221v3, Def. 5.3 and Remark 5.4).
-/
open Weighted

#print Weighted.smooth
#print Weighted.z
#print Weighted.weight
#print Weighted.legal
#print Weighted.cover
#print Weighted.leastLength
#print Weighted.stretch
#print Weighted.deg

#check Weighted.polynomial_cover_explicit
#check Weighted.polynomial_cover
#check Weighted.least_bounds_explicit
#check Weighted.bnpz_remark_5_4

#print axioms Weighted.RecordInput.weighted_cover
#print axioms Weighted.Regime.finish
#print axioms Weighted.square_lower
#print axioms Weighted.polynomial_cover_explicit
#print axioms Weighted.polynomial_cover
#print axioms Weighted.least_bounds_explicit
#print axioms Weighted.bnpz_remark_5_4

#check Weighted.Ends.quotient_dvd
#check Weighted.Ends.gap_necessary
#check Weighted.Ends.unique_slot
#check Weighted.Ends.valuation_bound
#print axioms Weighted.Ends.exchange
#print axioms Weighted.Ends.quotient_dvd
#print axioms Weighted.Ends.gap_necessary
#print axioms Weighted.Ends.shared_eq
#print axioms Weighted.Ends.prime_source
#print axioms Weighted.Ends.unique_slot
#print axioms Weighted.Ends.valuation_bound
