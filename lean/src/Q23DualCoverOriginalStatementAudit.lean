import RepairDuality

namespace Q23.RepairPercolation

theorem audit_exact_original_dual_obstruction_of_finite_cover (ω : Environment) (L : ℕ) (hL : 1 ≤ L)
    (hcover : FiniteOpenCover ω L) : ω ∈ DualObstruction L := dual_obstruction_of_finite_cover ω L hL hcover

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.audit_exact_original_dual_obstruction_of_finite_cover
