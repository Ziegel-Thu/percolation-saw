import RepairHarrisUniqueTrifurcation

namespace Q23.RepairPercolation.Harris

theorem audit_exact_original_trifurcation_count_boundary_bound (n : ℕ) (ω : Environment) :
    trifurcationCount n ω ≤ 8 * ((n : ℝ) + 1) := trifurcation_count_boundary_bound n ω

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.audit_exact_original_trifurcation_count_boundary_bound
#print axioms Q23.RepairPercolation.Harris.count_top_impossible
