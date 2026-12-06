import Q23CommonExitFidelityAudit
import RepairHarrisPhysicalEdgeIncidence

open MeasureTheory
namespace Q23.RepairPercolation
open Harris

/-- Exact target with the first four audited obligations filled:
cofinal physical circles, proper tails, open cross-colour disjointness,
and extraction of actual complementary open lattice edges. -/
theorem square_half_no_infinite_from_remaining_exit_specs
    (cover : LastExitCoversBox)
    (rot : CommonExitQuarterTurnCovariance) (cyl : CommonExitFiniteCylinder)
    (lim : CommonExitProbabilityLimits) (same : SameColorTailSeparation)
    (cut : NamedOuterCutConstruction) (order : OuterCutsPreserveCyclicOrder)
    (join : JoinNamedOuterCutPaths) (hit : FinitePathTopologicalIntersection)
    (unique : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω) :
    percolationMeasure (1 / 2) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_from_named_exit_specs
    common_disc_cofinal cover rot cyl lim actual_ray_properness
    actual_cross_color_exit_disjointness same cut order join hit
    actual_complementary_edge_realization unique

end Q23.RepairPercolation

#print axioms Q23.RepairPercolation.square_half_no_infinite_from_remaining_exit_specs
#print axioms Q23.RepairPercolation.Harris.common_disc_cofinal
#print axioms Q23.RepairPercolation.Harris.actual_ray_properness
#print axioms Q23.RepairPercolation.Harris.actual_cross_color_exit_disjointness
#print axioms Q23.RepairPercolation.Harris.actual_complementary_edge_realization
