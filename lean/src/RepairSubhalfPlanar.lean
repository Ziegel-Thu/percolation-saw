import RepairHarrisTail
import RepairHarrisUnique
import Q23CommonExitConditionalOnlyUnique

open MeasureTheory

namespace Q23.RepairPercolation

/-- Independent Harris/Zhang planar input at the self-dual parameter. Must be
proved from actual product law and square-lattice geometry, not from A, the
finite-size certificate, or ordinary subcritical decay (all are descendants). -/
theorem square_half_no_infinite :
    (percolationMeasure (1 / 2)) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_of_ae_unique_infinite
    (Harris.unique_infinite_ae (1 / 2) (by norm_num) (by norm_num))

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.square_half_no_infinite
