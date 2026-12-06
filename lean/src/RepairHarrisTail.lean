import RepairHarrisTailGraph
import RepairHarrisTailMeasurable
import RepairHarrisTailSigma
import RepairHarrisTailKolmogorov

open MeasureTheory
namespace Q23.RepairPercolation.Harris.Tail

/-- Actual parent composition: ambient measurable GLOBAL event + genuine
finite-edge invariance + measurable erasure give tail measurability; only then
apply existing product-law 0-1 and convert mass one to a.e. membership. -/
theorem any_infinite_zero_or_ae_of_children
    (hmeas : MeasurableSet AnyInfinite) (hinv : FiniteChangeInvariant AnyInfinite)
    (hmap : ∀ I : Finset Edge,
      Measurable[Exploration.coordinateSigma ((I : Set Edge)ᶜ), inferInstance] (eraseFinite I))
    (p : ℝ) : percolationMeasure p AnyInfinite = 0 ∨
      ∀ᵐ ω ∂percolationMeasure p, ω ∈ AnyInfinite := by
  have hs : OutsideSupported AnyInfinite :=
    supported_outside_of_invariance_of_erasure hmap AnyInfinite hmeas hinv
  have ht : MeasurableSet[edgeTailSigma] AnyInfinite :=
    measurable_in_tail_of_outside_support AnyInfinite hs
  exact zero_or_ae_of_zero_one p AnyInfinite hmeas
    (zero_one_of_tail_measurable p AnyInfinite ht)

end Q23.RepairPercolation.Harris.Tail

namespace Q23.RepairPercolation.Harris

/-- Genuine global Kolmogorov input, not fixed-root 0-1, uniqueness, or planar
no-coexistence. All actual finite-change/measurability children are instantiated;
no Harris/certificate/decay conclusion or altered law is an input. -/
theorem any_infinite_zero_or_ae (p : ℝ) :
    percolationMeasure p AnyInfinite = 0 ∨
      ∀ᵐ ω ∂percolationMeasure p, ω ∈ AnyInfinite :=
  Tail.any_infinite_zero_or_ae_of_children Tail.any_infinite_measurable
    Tail.any_infinite_finite_change_invariant Tail.erase_finite_measurable_outside p

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.Tail.any_infinite_zero_or_ae_of_children
#print axioms Q23.RepairPercolation.Harris.any_infinite_zero_or_ae
