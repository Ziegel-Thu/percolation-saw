import FoundationInterfaces

open Filter MeasureTheory
open scoped Topology

namespace Q23

/-- Theorem 1.1's probability and exponential assembly. The three explicit
inputs are the independently specified repair, cooling, and deterministic
transfer statements. This theorem checks their combination without requiring
any of the still-open geometric or percolation leaves. -/
theorem quenched_connective_constant_of_blocks (p : ℝ)
    (hrepair : Draft.SparseRepairStatement p)
    (hcooling : Draft.CoolingStatement p)
    (htransfer : Draft.HardTransferStatement) :
    ∃ μ : ℝ, μ ∈ Set.Icc 1 3 ∧
      ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex, inInfiniteCluster ω v →
        Tendsto (hardLogRate ω v) atTop (nhds (Real.log μ)) ∧
        Tendsto (hardRootRate ω v) atTop (nhds μ) := by
  obtain ⟨F, hF, hcool⟩ := hcooling
  refine ⟨Real.exp F, ⟨?_, ?_⟩, ?_⟩
  · simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hF.1
  · simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using
      Real.exp_le_exp.mpr hF.2
  · filter_upwards [hrepair, hcool] with ω hr hc
    intro v hv
    have h := htransfer ω v F hv (hr v hv) (hc v)
    simpa only [RootHardLimit, Real.log_exp] using h

end Q23

#print axioms Q23.quenched_connective_constant_of_blocks
