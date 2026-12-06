import RepairHarrisUniqueData
import RepairHarrisUniqueEnergyAux

open MeasureTheory
namespace Q23.RepairPercolation.Harris

/-- Finite energy in exactly the form consumed by merging and surgery.
This is an absolute-continuity statement, not invariance of the product law. -/
theorem forceFinite_quasiMeasurePreserving (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (I : Finset Edge) (a : Edge → Bool) :
    Measure.QuasiMeasurePreserving (forceFinite I a) (percolationMeasure p) (percolationMeasure p) := by
  exact EnergyAux.forceFinite_quasiMeasurePreserving_aux p hp0 hp1 I a

#print axioms Q23.RepairPercolation.Harris.forceFinite_quasiMeasurePreserving

/-- Countably many finite all-open modifications preserve any a.s. constant
cluster count, by finite energy. The number of clusters is NOT a tail variable. -/
theorem ae_count_stable_under_opening (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ∞) (hk : ∀ᵐ ω ∂percolationMeasure p, clusterCount ω = k) :
    ∀ᵐ ω ∂percolationMeasure p, ∀ I : Finset Edge,
      clusterCount (forceFinite I (fun _ => true) ω) = clusterCount ω := by
  have hforced : ∀ᵐ ω ∂percolationMeasure p, ∀ I : Finset Edge,
      clusterCount (forceFinite I (fun _ => true) ω) = k := by
    exact ae_all_iff.mpr (fun I => (forceFinite_quasiMeasurePreserving p hp0 hp1 I _).ae hk)
  filter_upwards [hk, hforced] with ω hω hI
  intro I
  exact (hI I).trans hω.symm

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.ae_count_stable_under_opening
