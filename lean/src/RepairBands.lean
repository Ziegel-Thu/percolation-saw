import RepairBandExtraction

open Filter MeasureTheory
namespace Q23.Repair

/-- Corollary 4.2 at the predetermined §4.3 counts. Actual combination of
uniform supply, deterministic parameters and three closed-domain extraction.
The invoked children remain explicit proof obligations until individually closed. -/
theorem threeBands_supply_ae (p : ℝ) (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ ω ∂percolationMeasure p, ∀ᶠ n : ℕ in atTop,
      ∀ x : Vertex, x ∈ box (0, 0) (2 * (n : ℝ)) → ThreeBandsAt ω A n x := by
  obtain ⟨B₀, hB₀, hparameters⟩ := band_parameters_eventually
  obtain ⟨C, hC, hsupply⟩ := uniformBandSupply_ae p hp_lower hp_upper B₀ hB₀
  obtain ⟨A, hA, hradius⟩ := three_supply_radius_eventually C hC
  refine ⟨A, hA, ?_⟩
  filter_upwards [hsupply] with ω hω
  filter_upwards [hω, hparameters, hradius] with n hn hp hr
  intro x hx
  exact threeBands_of_uniform_supply_at ω A C B₀ n hr.1 hr.2 hp.1 hp.2.1 hp.2.2 hn x hx

end Q23.Repair

#print axioms Q23.Repair.threeBands_supply_ae
