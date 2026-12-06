import RepairSharpness
import RepairDualLaw

namespace Q23.RepairPercolation

open MeasureTheory

/-- The actual crossing-edge coordinate bijection and Bool complement turn the
closed-primal dual model into independent Bernoulli(1-p). This is an event-law
identity, separate from the genuine deep subcritical theorem. -/
theorem closedDualConnection_measure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Vertex) (r : ℕ) :
    percolationMeasure p (ClosedDualConnection x r) =
      percolationMeasure (1 - p) (OpenConnection x r) := by
  have hpre : dualEnvironment ⁻¹' OpenConnection x r = ClosedDualConnection x r := by
    ext ω
    simp only [Set.mem_preimage, OpenConnection, ClosedDualConnection, Set.mem_setOf_eq,
      dual_walk_iff]
  calc
    percolationMeasure p (ClosedDualConnection x r) =
        percolationMeasure p (dualEnvironment ⁻¹' OpenConnection x r) := by rw [hpre]
    _ = ((percolationMeasure p).map dualEnvironment) (OpenConnection x r) := by
      exact (dualEnvironmentEquiv.measurableEmbedding.map_apply _ _).symm
    _ = percolationMeasure (1 - p) (OpenConnection x r) := by rw [dualEnvironment_map p hp0 hp1]

/-- Shared §4.1 statistical input: genuine subcritical theorem at 1-p,
transported along the actual dual-edge model, not a new external axiom. -/
theorem closedDual_subcritical_decay (p : ℝ)
    (hp_lower : 1 / 2 < p) (hp_upper : p < 1) : ClosedDualDecayBound p := by
  obtain ⟨C, c, hC, hc, hbound⟩ := ordinary_subcritical_decay (1 - p) (by linarith) (by linarith)
  refine ⟨C, c, hC, hc, ?_⟩
  intro x r hr
  rw [closedDualConnection_measure p (by linarith) hp_upper.le]
  exact hbound x r hr

end Q23.RepairPercolation

#print axioms Q23.RepairPercolation.closedDualConnection_measure
#print axioms Q23.RepairPercolation.closedDual_subcritical_decay
