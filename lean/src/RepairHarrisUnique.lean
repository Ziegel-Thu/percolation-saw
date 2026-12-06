import RepairHarrisUniqueErgodic
import RepairHarrisUniqueMerge
import RepairHarrisUniqueTrifurcation

open MeasureTheory
namespace Q23.RepairPercolation.Harris

/-- Independent finite-energy/amenable-lattice uniqueness theorem. The middle
layer must split/prove ergodicity, merging and trifurcation counting; the
critical no-infinite statement cannot be used to make uniqueness vacuous. -/
theorem unique_infinite_ae (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᵐ ω ∂percolationMeasure p, UniqueInfinite ω := by
  obtain ⟨k, hk⟩ := clusterCount_ae_constant p
  by_cases htop : k = ⊤
  · subst k
    exact (count_top_impossible p hp0 hp1 hk).elim
  · have hstable := ae_count_stable_under_opening p hp0 hp1 k hk
    filter_upwards [hk, hstable] with ω hω hI
    exact finite_count_stability_implies_unique ω (by simpa only [hω] using htop) hI

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.unique_infinite_ae
