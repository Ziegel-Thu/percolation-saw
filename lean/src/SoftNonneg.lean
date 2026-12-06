import SoftCore
import HardMass

open Filter MeasureTheory
open scoped Topology
namespace Q23

/-- The nonnegative free-energy argument uses an event of positive probability
inside the original unconditioned environment measure. It never changes that
measure to a conditioned percolation law. -/
theorem soft_freeEnergy_nonneg_of_positive_cluster
    (hfixed : SoftFixedTemperatureLimit) (p : ℝ)
    (hpositive : (percolationMeasure p) {ω | inInfiniteCluster ω (0, 0)} ≠ 0)
    (β : ℝ) (hβ : 0 < β) : 0 ≤ softFreeEnergy p β := by
  obtain ⟨ω, hω, hlimit⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpositive
    (ae_restrict_of_ae (hfixed p β hβ))
  have hnonneg (n : ℕ) : 0 ≤ softLog ω (0, 0) n β / (n : ℝ) := by
    have hσ : (1 : ℝ) ≤ (sigma ω (0, 0) n : ℝ) := by
      exact_mod_cast sigma_pos_of_infinite ω (0, 0) n hω
    have hZ : (1 : ℝ) ≤ softPartition ω (0, 0) n β :=
      hσ.trans (soft_partition_ge_sigma ω (0, 0) n β)
    exact div_nonneg (Real.log_nonneg hZ) (Nat.cast_nonneg n)
  exact ge_of_tendsto (hlimit (0, 0)) (Eventually.of_forall hnonneg)

end Q23
#print axioms Q23.soft_freeEnergy_nonneg_of_positive_cluster
