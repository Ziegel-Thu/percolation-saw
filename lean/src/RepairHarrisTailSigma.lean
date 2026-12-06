import RepairHarrisTailData
import RepairExplorationRevelation

open MeasureTheory
namespace Q23.RepairPercolation.Harris.Tail

/-- Actual erasure factor from the OUTSIDE sigma algebra to the original
product space. The erasure is not asserted to preserve the Bernoulli law. -/
theorem erase_finite_measurable_outside (I : Finset Edge) :
    Measurable[Exploration.coordinateSigma ((I : Set Edge)ᶜ), inferInstance] (eraseFinite I) := by
  classical
  letI : MeasurableSpace Environment := Exploration.coordinateSigma ((I : Set Edge)ᶜ)
  apply measurable_pi_lambda
  intro e
  by_cases he : e ∈ I
  · simpa only [eraseFinite, if_pos he] using
      (measurable_const : Measurable (fun _ : Environment => false))
  · simpa only [eraseFinite, if_neg he] using
      (Exploration.coordinate_measurable ((I : Set Edge)ᶜ) e he)

/-- Actual bridge, not an unsupported inference from infinite-coordinate
pointwise dependence: E equals the measurable erasure preimage of ambient E. -/
theorem supported_outside_of_invariance_of_erasure
    (hmap : ∀ I : Finset Edge,
      Measurable[Exploration.coordinateSigma ((I : Set Edge)ᶜ), inferInstance] (eraseFinite I))
    (E : Set Environment) (hE : MeasurableSet E) (hinv : FiniteChangeInvariant E) :
    OutsideSupported E := by
  intro I
  have heq : eraseFinite I ⁻¹' E = E := by
    ext ω
    exact (hinv I ω (eraseFinite I ω) (fun e he => by simp [eraseFinite, he])).symm
  rw [← heq]
  exact (hmap I) hE

theorem supported_outside_of_invariance
    (E : Set Environment) (hE : MeasurableSet E) (hinv : FiniteChangeInvariant E) :
    OutsideSupported E :=
  supported_outside_of_invariance_of_erasure erase_finite_measurable_outside E hE hinv

end Q23.RepairPercolation.Harris.Tail
#print axioms Q23.RepairPercolation.Harris.Tail.erase_finite_measurable_outside
#print axioms Q23.RepairPercolation.Harris.Tail.supported_outside_of_invariance_of_erasure
#print axioms Q23.RepairPercolation.Harris.Tail.supported_outside_of_invariance
