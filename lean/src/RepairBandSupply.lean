import RepairLocalSupply

open Filter MeasureTheory
namespace Q23.Repair

/-- Lemma 4.1: actual combination of common local probability supply with the
deterministic coarse-grid construction. Neither child is an external axiom. -/
theorem uniformBandSupply_ae (p : ℝ) (hp_lower : 1 / 2 < p) (hp_upper : p < 1)
    (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂percolationMeasure p,
      ∀ᶠ n : ℕ in atTop, UniformBandSupplyAt ω C B₀ n := by
  obtain ⟨a, ha, hlocal⟩ := commonLocalGood_ae p hp_lower hp_upper
  obtain ⟨C, hC, hlift⟩ := uniform_supply_of_commonLocalGood a B₀ ha hB₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlocal] with ω hω
  filter_upwards [hω, hlift] with n hn hl
  exact hl ω hn

end Q23.Repair

#print axioms Q23.Repair.uniformBandSupply_ae
