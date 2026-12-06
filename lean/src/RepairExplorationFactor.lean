import RepairExplorationData

open MeasureTheory
namespace Q23.RepairPercolation.Exploration

private theorem sigma_mono {I J : Set Edge} (h : I ⊆ J) : coordinateSigma I ≤ coordinateSigma J := by
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  exact le_iSup_of_le e (le_iSup_of_le (h he) le_rfl)

private theorem support_mono {I J : Set Edge} {E : Set Environment}
    (h : I ⊆ J) (hE : EventSupported I E) : EventSupported J E :=
  (sigma_mono h) E hE

private theorem support_inter {I J : Set Edge} {E F : Set Environment}
    (hE : EventSupported I E) (hF : EventSupported J F) : EventSupported (I ∪ J) (E ∩ F) :=
  (support_mono Set.subset_union_left hE).inter (support_mono Set.subset_union_right hF)

private theorem factor_supported (q : ℝ) {I J : Set Edge} (hIJ : Disjoint I J)
    {E F : Set Environment} (hE : EventSupported I E) (hF : EventSupported J F) :
    percolationMeasure q (E ∩ F) = percolationMeasure q E * percolationMeasure q F := by
  have hi := ProbabilityTheory.indep_iSup_of_disjoint
    (μ := percolationMeasure q)
    (m := fun e : Edge => (inferInstance : MeasurableSpace Bool).comap (fun ω : Environment => ω e))
    (fun e => (measurable_pi_apply e).comap_le) (percolationMeasure_iIndepFun q).iIndep hIJ
  exact (ProbabilityTheory.Indep_iff _ _ _).mp hi E F hE hF

private theorem bond_eq (x y : Vertex) (hxy : latticeAdj x y) :
    bondOpen x y = {ω : Environment | ω (edgeOfAdjacent x y hxy) = true} := by
  ext ω
  simp [bondOpen, openAdj, hxy]

private theorem bond_support (x y : Vertex) (hxy : latticeAdj x y) :
    EventSupported {edgeOfAdjacent x y hxy} (bondOpen x y) := by
  rw [bond_eq x y hxy]
  let e := edgeOfAdjacent x y hxy
  have hm : MeasurableSet[(inferInstance : MeasurableSpace Bool).comap (fun ω : Environment => ω e)]
      {ω : Environment | ω e = true} := by
    rw [MeasurableSpace.measurableSet_comap]
    exact ⟨{true}, measurableSet_singleton _, rfl⟩
  have hmle : (inferInstance : MeasurableSpace Bool).comap (fun ω : Environment => ω e) ≤
      coordinateSigma {e} := by
    exact le_iSup_of_le e (le_iSup_of_le (Set.mem_singleton e) le_rfl)
  exact hmle _ hm

private theorem bond_mass (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x y : Vertex) (hxy : latticeAdj x y) :
    percolationMeasure q (bondOpen x y) = ENNReal.ofReal q := by
  let e := edgeOfAdjacent x y hxy
  have heq : bondOpen x y = (fun ω : Environment => ω e) ⁻¹' {true} := bond_eq x y hxy
  have hreal : (percolationMeasure q).real (bondOpen x y) = q := by
    rw [heq, measureReal_def, ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true),
      percolationMeasure_map_eval]
    exact edgeMeasure_open ⟨hq0, hq1⟩
  calc
    percolationMeasure q (bondOpen x y) = ENNReal.ofReal ((percolationMeasure q).real (bondOpen x y)) :=
      (ENNReal.ofReal_toReal (measure_ne_top (percolationMeasure q) _)).symm
    _ = ENNReal.ofReal q := congrArg _ hreal

private theorem disjoint_reveal_tail (S C : Finset Vertex) :
    Disjoint (revealEdges S C) (outsideEdges C) := by
  apply Set.disjoint_left.mpr
  intro e heR heT
  obtain ⟨v, hvC, hve⟩ := heR.2
  exact (heT v hve) hvC

private theorem bridge_not_reveal (S C : Finset Vertex) (x y : Vertex)
    (hxy : latticeAdj x y) (hy : y ∉ S) :
    edgeOfAdjacent x y hxy ∉ revealEdges S C := by
  intro he
  apply hy
  apply he.1 y
  simp [edgeOfAdjacent]

private theorem bridge_not_tail (C : Finset Vertex) (x y : Vertex)
    (hxy : latticeAdj x y) (hx : x ∈ C) :
    edgeOfAdjacent x y hxy ∉ outsideEdges C := by
  intro he
  apply he x _ hx
  simp [edgeOfAdjacent]

/-- This is only the concrete application of existing independent-product
coordinate sigma-algebras, not a new independence axiom. No division by q,
1-q or the cluster-event probability; q=0,1 remain valid. -/
theorem revealed_bridge_tail_factor_of_support
    (hcluster : ClusterSupport) (htail : TailSupport) : FactorizationLaw := by
  intro q hq0 hq1 S C x y r hroot hCS hx hy hxy
  let e : Edge := edgeOfAdjacent x y hxy
  have hR : EventSupported (revealEdges S C) (clusterEvent S C) := hcluster S C hroot hCS
  have hB : EventSupported {e} (bondOpen x y) := bond_support x y hxy
  have hT : EventSupported (outsideEdges C) (AvoidConnection C y r) := htail C y r
  have hRT := disjoint_reveal_tail S C
  have heR : e ∉ revealEdges S C := bridge_not_reveal S C x y hxy hy
  have heT : e ∉ outsideEdges C := bridge_not_tail C x y hxy hx
  have hRB : Disjoint (revealEdges S C) ({e} : Set Edge) := by
    simp [Set.disjoint_singleton_right, heR]
  have hBT : Disjoint ({e} : Set Edge) (outsideEdges C) := by
    simp [Set.disjoint_singleton_left, heT]
  have hRBT : Disjoint (revealEdges S C) ({e} ∪ outsideEdges C) := by
    exact Set.disjoint_union_right.mpr ⟨hRB, hRT⟩
  have h1 := factor_supported q hRBT hR (support_inter hB hT)
  have h2 := factor_supported q hBT hB hT
  rw [Set.inter_assoc, h1, h2, bond_mass q hq0 hq1 x y hxy, mul_assoc]


end Q23.RepairPercolation.Exploration
#print axioms Q23.RepairPercolation.Exploration.revealed_bridge_tail_factor_of_support
