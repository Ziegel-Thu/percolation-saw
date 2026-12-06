import Q23CommonExitDeterministic
import RepairHarrisCommonExitRotation
import RepairHarrisCommonExitLastContact
import RepairHarrisCommonExitLimits

open MeasureTheory
namespace Q23.RepairPercolation
open Harris

/-- The corrected Harris/Zhang proof of the exact original conclusion,
with the independently assigned uniqueness theorem as its only remaining input. -/
theorem square_half_no_infinite_of_ae_unique_infinite
    (unique : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω) :
    percolationMeasure (1 / 2) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_from_remaining_probability actual_last_exit_covers_box
    actual_common_exit_quarter_turn_covariance actual_common_exit_finite_cylinder
    actual_common_exit_probability_limits unique

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.square_half_no_infinite_of_ae_unique_infinite
