import Q23CommonExitConditionalOnlyUnique

open MeasureTheory
namespace Q23.IntegrationAudit

/-- Exact original exported conclusion with its one independently assigned
Harris uniqueness input. In particular, there is no finite crossing input. -/
theorem original_square_half_goal_from_uniqueness
    (h : ∀ᵐ ω ∂percolationMeasure (1 / 2), RepairPercolation.Harris.UniqueInfinite ω) :
    (percolationMeasure (1 / 2)) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  RepairPercolation.square_half_no_infinite_of_ae_unique_infinite h

end Q23.IntegrationAudit
#print axioms Q23.IntegrationAudit.original_square_half_goal_from_uniqueness
