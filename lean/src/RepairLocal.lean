import RepairBands
import RepairScale
import HardCounting
import RepairLocalStep

open Filter MeasureTheory
namespace Q23.Repair

/-- Reuse the public hard-stream lattice counts; this is only finite unions
of the actual editable boxes, not a new SAW-counting proof. -/
theorem edgeBudget_of_box_counts (A : ℝ) (n : ℕ) (hn : 1 ≤ n) (v : Vertex) :
    EdgeBudget A 12 n (boxBudgetSize A n) v := by
  classical
  let F := (Q23.innerEdges_box_finite v (n : ℝ)).toFinset
  let E (f : Edge) :=
    (Q23.innerEdges_box_finite (edgeAnchor f) (repairRadius A n : ℝ)).toFinset
  have hEcard (f : Edge) : (E f).card ≤ boxBudgetSize A n := by
    dsimp [E, boxBudgetSize]
    rw [← Set.ncard_eq_toFinset_card _
      (Q23.innerEdges_box_finite (edgeAnchor f) (repairRadius A n : ℝ)),
      Q23.innerEdges_box_ncard]
    nlinarith
  refine ⟨F, ?_, ?_, ?_⟩
  · dsimp [F]
    rw [← Set.ncard_eq_toFinset_card _ (Q23.innerEdges_box_finite v (n : ℝ))]
    exact Q23.innerEdges_box_ncard_le v n hn
  · intro γ e he
    simpa only [F, Set.Finite.mem_toFinset] using (Q23.saw_edges_subset_box γ he)
  · intro K _hKF
    refine ⟨K.biUnion E, ?_, ?_⟩
    · intro e
      simp only [Finset.mem_biUnion, E, Set.Finite.mem_toFinset,
        repairSupport, repairSupportAt, Set.mem_setOf_eq]
    · calc
        (K.biUnion E).card ≤ ∑ f ∈ K, (E f).card := Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ K, boxBudgetSize A n := Finset.sum_le_sum (fun f _hf => hEcard f)
        _ = K.card * boxBudgetSize A n := by simp

/-- Pure lattice box counting and logarithmic growth, with no percolation input. -/
theorem edge_budget_eventually (A : ℝ) (hA : 0 < A) :
    ∃ (C : ℝ) (D : ℕ), 1 ≤ C ∧ 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      (boxBudgetSize A n : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 4 ∧
      ∀ v : Vertex, v ∈ box (0, 0) (n : ℝ) →
        EdgeBudget A D n (boxBudgetSize A n) v := by
  obtain ⟨C, hC, hscale⟩ := repairScale_estimates A hA
  refine ⟨C, 12, hC, by norm_num, ?_⟩
  filter_upwards [hscale, eventually_ge_atTop 1] with n hn hn1
  exact ⟨hn.1, fun v _hv => edgeBudget_of_box_counts A n hn1 v⟩

/-- Equation (4.1) at the radius fixed before the size estimate. -/
theorem auxiliary_size_eventually (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 ≤ n ^ 3 := by
  obtain ⟨C, _hC, h⟩ := repairScale_estimates A hA
  filter_upwards [h] with n hn
  exact hn.2

/-- §4.3's deterministic application of combing plus endpoint reconnection.
Still owned by the middle layer: local combing and reconnection must be split
and established, rather than treating the three supplied annuli as a magic
repair oracle. -/
theorem singleEdge_of_threeBands (ω : Environment) (A : ℝ) (n : ℕ)
    (hsize : 3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 ≤ n ^ 3)
    (hbands : ∀ x : Vertex, x ∈ box (0, 0) (2 * (n : ℝ)) → ThreeBandsAt ω A n x) :
    SingleEdgeRepair ω A n (boxBudgetSize A n) := by
  intro v hv hInf γ P hlen hsub e he
  exact singleEdge_from_combedDiskData ω A n v hInf P e he
    (combedDiskData_of_threeBands ω A n hsize hbands v hv γ P hlen hsub e he)

/-- The genuine geometric node still to be split through §2 disk irrelevance,
§3 combing, §4.1 common open annuli, and §4.2 endpoint reconnection.
The middle layer retains ownership; this entire node is NOT a worker card. -/
theorem singleEdge_supply_ae (p : ℝ) (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ ω ∂percolationMeasure p,
      ∀ᶠ n : ℕ in atTop, SingleEdgeRepair ω A n (boxBudgetSize A n) := by
  obtain ⟨A, hA, hbands⟩ := threeBands_supply_ae p hp_lower hp_upper
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbands] with ω hω
  filter_upwards [hω, auxiliary_size_eventually A hA] with n hn hsize
  exact singleEdge_of_threeBands ω A n hsize hn

/-- Actual combination of common geometric supply and deterministic box budgets. -/
theorem common_singleEdge_inputs_ae (p : ℝ) (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    ∃ (A C : ℝ) (D : ℕ), 0 < A ∧ 1 ≤ C ∧ 1 ≤ D ∧
      ∀ᵐ ω ∂percolationMeasure p, ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ, (M : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 4 ∧
          SingleEdgeRepair ω A n M ∧
          ∀ v : Vertex, v ∈ box (0, 0) (n : ℝ) → EdgeBudget A D n M v := by
  obtain ⟨A, hA, hstep⟩ := singleEdge_supply_ae p hp_lower hp_upper
  obtain ⟨C, D, hC, hD, hb⟩ := edge_budget_eventually A hA
  refine ⟨A, C, D, hA, hC, hD, ?_⟩
  filter_upwards [hstep] with ω hω
  filter_upwards [hω, hb] with n hn hb
  exact ⟨boxBudgetSize A n, hb.1, hn, hb.2⟩

end Q23.Repair

#print axioms Q23.Repair.edgeBudget_of_box_counts
#print axioms Q23.Repair.edge_budget_eventually
#print axioms Q23.Repair.auxiliary_size_eventually
#print axioms Q23.Repair.common_singleEdge_inputs_ae
