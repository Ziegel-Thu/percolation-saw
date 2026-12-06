import Q23CommonExitFirstProofs
import RepairHarrisCommonExitNamedCuts

open MeasureTheory
namespace Q23.RepairPercolation
open Harris

/-- The exact parent conclusion, now with the named outer cut
obligation discharged using only the preceding ray and connectivity data. -/
theorem square_half_no_infinite_after_named_cuts
    (cover : LastExitCoversBox)
    (rot : CommonExitQuarterTurnCovariance) (cyl : CommonExitFiniteCylinder)
    (lim : CommonExitProbabilityLimits) (same : SameColorTailSeparation)
    (order : OuterCutsPreserveCyclicOrder)
    (join : JoinNamedOuterCutPaths) (hit : FinitePathTopologicalIntersection)
    (unique : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω) :
    percolationMeasure (1 / 2) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_from_remaining_exit_specs cover rot cyl lim
    same actual_named_outer_cut_construction order join hit unique

end Q23.RepairPercolation

#print axioms Q23.RepairPercolation.square_half_no_infinite_after_named_cuts
