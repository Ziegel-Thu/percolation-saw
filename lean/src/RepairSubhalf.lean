import RepairSubhalfPlanar
import RepairSubhalfMonotonicity

namespace Q23.RepairPercolation

/-- Pointwise independent planar lower-critical input required by the finite
Russo certificate assembly. No alternate box/theta definition is introduced. -/
theorem square_subhalf_no_infinite (r : ℝ) (hr0 : 0 ≤ r) (hrhalf : r < 1 / 2) :
    (percolationMeasure r) {ω | inInfiniteCluster ω (0, 0)} = 0 := by
  apply le_antisymm _ bot_le
  calc
    _ ≤ (percolationMeasure (1 / 2)) {ω | inInfiniteCluster ω (0, 0)} :=
      infinite_cluster_measure_mono r (1 / 2) hr0 hrhalf.le (by norm_num)
    _ = 0 := square_half_no_infinite

end Q23.RepairPercolation

#print axioms Q23.RepairPercolation.square_subhalf_no_infinite
