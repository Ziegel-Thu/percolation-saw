import RepairHarrisUniqueData
import RepairHarrisUniqueMeasurable
import RepairHarrisUniqueShift

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

/-- Countability of ℕ∞ and shift ergodicity give the a.s. constant count.
This proof does not use the finite-change invariance of AnyInfinite. -/
theorem clusterCount_ae_constant (p : ℝ) :
    ∃ k : ℕ∞, ∀ᵐ ω ∂percolationMeasure p, clusterCount ω = k := by
  have hpos : ∃ k : ℕ∞, percolationMeasure p {ω | clusterCount ω = k} ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hzero := measure_iUnion_null hn
    have hcover : (⋃ k : ℕ∞, {ω : Environment | clusterCount ω = k}) = Set.univ := by
      ext ω
      simp
    rw [hcover, measure_univ] at hzero
    exact one_ne_zero hzero
  obtain ⟨k, hk⟩ := hpos
  refine ⟨k, ?_⟩
  have hinv : ∀ z : Vertex,
      Q23.RepairTranslation.translateEnvironment z ⁻¹' {ω | clusterCount ω = k} =
        {ω | clusterCount ω = k} := by
    intro z
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, clusterCount_translate]
  exact (translation_invariant_zero_or_ae p _ (clusterCount_fiber_measurable k) hinv).resolve_left hk

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.clusterCount_ae_constant
