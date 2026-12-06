import Q23CommonExitWithNamedCuts
import RepairHarrisCommonExitJoin

open MeasureTheory
namespace Q23.RepairPercolation
open Harris

/-- Same conclusion, with actual finite connector construction,
first outer contacts and joining of the clipped traces filled. -/
theorem square_half_no_infinite_after_joined_traces
    (cover : LastExitCoversBox)
    (rot : CommonExitQuarterTurnCovariance) (cyl : CommonExitFiniteCylinder)
    (lim : CommonExitProbabilityLimits) (same : SameColorTailSeparation)
    (order : OuterCutsPreserveCyclicOrder) (hit : FinitePathTopologicalIntersection)
    (unique : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω) :
    percolationMeasure (1 / 2) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_after_named_cuts cover rot cyl lim
    same order actual_join_named_outer_cut_paths hit unique

end Q23.RepairPercolation

#print axioms Q23.RepairPercolation.square_half_no_infinite_after_joined_traces
