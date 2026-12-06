import RepairHarrisCommonExitOuterCutSpec
import RepairHarrisCommonExitGeometryBase
import RepairHarrisAlternatingCounterexample

open MeasureTheory
namespace Q23.RepairPercolation
open Harris

-- The result below is the original RepairSubhalfPlanar.square_half_no_infinite
-- proposition, with the audited substatements as explicit arguments.
example
    (cofinal : CommonDiscCofinal) (cover : LastExitCoversBox)
    (rot : CommonExitQuarterTurnCovariance) (cyl : CommonExitFiniteCylinder)
    (lim : CommonExitProbabilityLimits)
    (proper : ActualRayProperness) (cross : CrossColorExitDisjointness)
    (same : SameColorTailSeparation)
    (cut : NamedOuterCutConstruction) (order : OuterCutsPreserveCyclicOrder)
    (join : JoinNamedOuterCutPaths) (hit : FinitePathTopologicalIntersection)
    (dual : ComplementaryEdgeRealization)
    (unique : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω) :
    percolationMeasure (1 / 2) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_from_named_exit_specs
    cofinal cover rot cyl lim proper cross same cut order join hit dual unique

end Q23.RepairPercolation

#print axioms Q23.RepairPercolation.Harris.not_finite_alternating_crossing
#print axioms Q23.RepairPercolation.square_half_no_infinite_from_named_exit_specs
#print axioms Q23.RepairPercolation.Harris.boundary_edge_exit_some_arc
#print axioms Q23.RepairPercolation.Harris.commonExit_monotone
#print axioms Q23.RepairPercolation.Harris.common_exit_exhaustion_from_box_cover
#print axioms Q23.RepairPercolation.Harris.common_exit_marginal_symmetry_from_covariance
#print axioms Q23.RepairPercolation.Harris.common_exit_correlation_from_cutoffs
#print axioms Q23.RepairPercolation.Harris.genuine_alternate_extract_from_geometric_leaves
#print axioms Q23.RepairPercolation.Harris.alternating_outer_path_construction_from_named_cuts
