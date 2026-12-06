import RepairHarrisCommonExitSameColor

open MeasureTheory
namespace Q23.RepairPercolation
open Harris

namespace Harris
/-- The full revised deterministic Harris/Zhang extraction, assembled
only from proved geometry and the two explicit uniqueness premises
already present in GenuineAlternateFiniteExtraction. -/
theorem actual_genuine_alternate_finite_extraction : GenuineAlternateFiniteExtraction :=
  genuine_alternate_extract_from_geometric_leaves
    actual_ray_properness actual_cross_color_exit_disjointness
    actual_same_color_tail_separation
    (alternating_outer_path_construction_from_named_cuts actual_named_outer_cut_construction
      actual_outer_cuts_preserve_cyclic_order actual_join_named_outer_cut_paths)
    actual_finite_path_topological_intersection actual_complementary_edge_realization
end Harris

/-- The exact original Harris conclusion, with no geometric premise
left in the new route. The probabilistic hypotheses are explicit. -/
theorem square_half_no_infinite_from_remaining_probability
    (cover : LastExitCoversBox)
    (rot : CommonExitQuarterTurnCovariance) (cyl : CommonExitFiniteCylinder)
    (lim : CommonExitProbabilityLimits)
    (unique : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω) :
    percolationMeasure (1 / 2) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_after_annular_order cover rot cyl lim actual_same_color_tail_separation unique

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.Harris.actual_genuine_alternate_finite_extraction
#print axioms Q23.RepairPercolation.square_half_no_infinite_from_remaining_probability
