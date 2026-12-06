import Repair
import Soft
import Hard
import MainAssembly

open Filter MeasureTheory
open scoped Topology

namespace Q23

/-- Theorem 1.1. The environment event may depend on the fixed parameter p.
This proof actually combines the three direct blocks; their outstanding
proof obligations are exposed by the axiom audit below. -/
theorem quenched_connective_constant (p : ℝ)
    (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    ∃ μ : ℝ, μ ∈ Set.Icc 1 3 ∧
      ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex, inInfiniteCluster ω v →
        Tendsto (hardLogRate ω v) atTop (nhds (Real.log μ)) ∧
        Tendsto (hardRootRate ω v) atTop (nhds μ) := by
  exact quenched_connective_constant_of_blocks p
    (sparseRepair_ae p hp_lower hp_upper)
    (coolingLimit_ae p hp_lower hp_upper)
    hardLimit_of_repair_cooling

/-- The exact proposition in the reviewed interface module is instantiated. -/
theorem mainStatement : Draft.MainStatement := quenched_connective_constant

end Q23

#print axioms Q23.quenched_connective_constant
#print axioms Q23.mainStatement
