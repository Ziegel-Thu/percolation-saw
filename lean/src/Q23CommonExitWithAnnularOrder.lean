import Q23CommonExitWithDiskCrossing
import RepairHarrisCommonExitAnnularOrder

open MeasureTheory
namespace Q23.RepairPercolation
open Harris

/-- Same parent conclusion; the order of the actual outer cuts has
been proved separately and is no longer a premise. -/
theorem square_half_no_infinite_after_annular_order
    (cover : LastExitCoversBox)
    (rot : CommonExitQuarterTurnCovariance) (cyl : CommonExitFiniteCylinder)
    (lim : CommonExitProbabilityLimits) (same : SameColorTailSeparation)
    (unique : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω) :
    percolationMeasure (1 / 2) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_after_disk_crossing cover rot cyl lim same
    actual_outer_cuts_preserve_cyclic_order unique

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.square_half_no_infinite_after_annular_order
