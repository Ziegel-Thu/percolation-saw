import SoftZeroTemperature
import SoftDiagonal

namespace Q23

/-- Complete §5 assembly with two explicit mathematical inputs:
finite-product convex-distance exponential moments, and positive probability of
an infinite root under the original unconditioned measure. Neither premise is a
cooling conclusion. This isolates the already-proved analytic/limit chain from
those two genuine mathematical dependencies; the moment input is now proved. -/
theorem coolingLimit_of_moment_positiveCluster
    (hmoment : FiniteConvexDistanceMoment) (p : ℝ)
    (hpositive : (percolationMeasure p) {ω | inInfiniteCluster ω (0, 0)} ≠ 0) :
    Draft.CoolingStatement p := by
  have hconcentration : SoftConcentrationBound :=
    soft_concentration_of_split
      (concentration_of_median_split
        (finite_convex_median_tail_of_distance
          (finite_convex_distance_bound_of_moment hmoment))
        finite_median_mean_gap)
      soft_model_convex_representation
  have hsubadditive : SoftAlmostSubadditive :=
    soft_almost_subadditive_of_concentration hconcentration
  have hmean : SoftMeanLimitData :=
    soft_mean_limits_of_estimates_subadditive soft_mean_estimates hsubadditive
  have hfixed : SoftFixedTemperatureLimit :=
    soft_fixed_temperature_of_concentration_mean hconcentration hmean
  have hnonneg : ∀ β : ℝ, 0 < β → 0 ≤ softFreeEnergy p β :=
    fun β hβ => soft_freeEnergy_nonneg_of_positive_cluster hfixed p hpositive β hβ
  refine ⟨zeroTemperatureFreeEnergy p,
    (soft_zero_temperature_order soft_mean_estimates hmean p hnonneg).1, ?_⟩
  exact soft_cooling_ae_of_mean_fluctuations p (zeroTemperatureFreeEnergy p)
    (soft_cooling_mean_of_uniform_bound soft_mean_estimates hmean p hnonneg)
    (soft_cooling_fluctuations_of_concentration hconcentration p)

/-- All local §5 proofs instantiated: only the original-measure positive
infinite-cluster event is supplied as an explicit cross-stream premise. -/
theorem coolingLimit_of_positiveCluster (p : ℝ)
    (hpositive : (percolationMeasure p) {ω | inInfiniteCluster ω (0, 0)} ≠ 0) :
    Draft.CoolingStatement p :=
  coolingLimit_of_moment_positiveCluster finite_convex_distance_moment p hpositive

/-- §5: a deterministic zero-temperature free energy in [0, log 3], with
full-sequence diagonal cooling simultaneously at all lattice roots. -/
theorem coolingLimit_ae (p : ℝ) (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    Draft.CoolingStatement p := by
  exact coolingLimit_of_positiveCluster p
    (origin_infiniteCluster_measure_ne_zero p hp_lower hp_upper)

end Q23

#print axioms Q23.coolingLimit_of_moment_positiveCluster
#print axioms Q23.coolingLimit_of_positiveCluster
#print axioms Q23.coolingLimit_ae
