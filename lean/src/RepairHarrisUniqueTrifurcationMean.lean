import RepairHarrisUniqueTrifurcationMeanAux

open MeasureTheory
namespace Q23.RepairPercolation.Harris

/-- Stationarity and measurability, separately from the forest estimate, give
the mean of the finite indicator sum. The box contains (2n+1)^2 vertices.
This leaf does NOT prove forest pruning, the BK surgery, or uniqueness. -/
theorem trifurcation_count_mean (p : ℝ) (n : ℕ) :
    Integrable (trifurcationCount n) (percolationMeasure p) ∧
    (∫ ω, trifurcationCount n ω ∂percolationMeasure p) =
      (2 * (n : ℝ) + 1) ^ 2 *
        (percolationMeasure p {ω | Trifurcation ω (0, 0)}).toReal := by
  classical
  have hi (v : Vertex) := trifurcation_indicator_data p v
  constructor
  · exact integrable_finsetSum (originBoxVertices n) (fun v _ => (hi v).1)
  · change (∫ ω, ∑ v ∈ originBoxVertices n,
        if Trifurcation ω v then (1 : ℝ) else 0 ∂percolationMeasure p) = _
    rw [integral_finsetSum _ (fun v _ => (hi v).1)]
    calc
      (∑ v ∈ originBoxVertices n,
          ∫ ω, if Trifurcation ω v then (1 : ℝ) else 0 ∂percolationMeasure p) =
          ∑ _v ∈ originBoxVertices n,
            (percolationMeasure p {ω | Trifurcation ω (0, 0)}).toReal :=
        Finset.sum_congr rfl (fun v _ => (hi v).2)
      _ = ((originBoxVertices n).card : ℝ) *
          (percolationMeasure p {ω | Trifurcation ω (0, 0)}).toReal := by
        simp
      _ = _ := by rw [trifurcation_originBox_card]

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.trifurcation_count_mean
