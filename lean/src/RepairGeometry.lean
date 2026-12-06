import RepairLocal
import RepairIteration
import RepairEncoding

open Filter MeasureTheory
namespace Q23
namespace Repair

/-- Actual deterministic combination of iteration and precise fiber encoding. -/
theorem fineRepairAt_of_inputs (ω : Environment) (A C : ℝ) (D n M : ℕ)
    (hM : (M : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 4)
    (hstep : SingleEdgeRepair ω A n M) (v : Vertex)
    (hv : v ∈ box (0, 0) (n : ℝ)) (hInf : inInfiniteCluster ω v)
    (hbudget : EdgeBudget A D n M v) : FineGeometricRepairAt ω A C D n v := by
  obtain ⟨Φ, hΦ⟩ := supportedMap_of_singleEdge ω A n M hstep v hv hInf
  refine ⟨M, hM, Φ, hΦ, ?_⟩
  intro k η
  exact fiber_bound_of_support ω A D n M v hbudget Φ (fun γ => (hΦ γ).2.1) k η

end Repair

/-- Fine Theorem 1.2, retaining the binomial estimate. Pending precisely the
explicit inputs invoked below; a compiled combination is NOT proof closure. -/
theorem fineGeometricRepair_ae (p : ℝ) (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    Repair.FineGeometricRepairStatement p := by
  obtain ⟨A, C, D, hA, hC, hD, h⟩ :=
    Repair.common_singleEdge_inputs_ae p hp_lower hp_upper
  refine ⟨A, C, D, hA, hC, hD, ?_⟩
  filter_upwards [h] with ω hω
  filter_upwards [hω] with n hn
  obtain ⟨M, hM, hstep, hbudget⟩ := hn
  intro v hv hInf
  exact Repair.fineRepairAt_of_inputs ω A C D n M hM hstep v hv hInf (hbudget v hv)

end Q23

#print axioms Q23.Repair.fineRepairAt_of_inputs
#print axioms Q23.fineGeometricRepair_ae
