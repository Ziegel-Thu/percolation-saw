import RepairHarrisCommonExitDiskCrossing

open MeasureTheory
namespace Q23.RepairPercolation
open Harris

/-- Same parent conclusion, leaving the same-colour exterior
separation, annular order, and probability inputs visible. -/
theorem square_half_no_infinite_after_disk_crossing
    (cover : LastExitCoversBox)
    (rot : CommonExitQuarterTurnCovariance) (cyl : CommonExitFiniteCylinder)
    (lim : CommonExitProbabilityLimits) (same : SameColorTailSeparation)
    (order : OuterCutsPreserveCyclicOrder)
    (unique : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω) :
    percolationMeasure (1 / 2) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_after_joined_traces cover rot cyl lim
    same order actual_finite_path_topological_intersection unique

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.square_half_no_infinite_after_disk_crossing
