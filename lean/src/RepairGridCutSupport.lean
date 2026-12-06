import RepairGridCutData

namespace Q23.Repair

/-- Exact support leaf: derived from cycle interval partition and local
column/exterior support, NOT a supplied premise of the original theorem. -/
theorem grid43_cut_exterior_support {G : FiniteMultigraph} (S : GraphCycle G)
    (M : Grid43Subdivision G) (O : GridSixOrder S M) (A : SixCutArcs S O.order)
    (K : GridArcPartition S M O A) :
    S.edgeSet \ M.edges = {e | ∃ i, e ∈ ((exteriorPaths K) i).edgeSet} ∧
    S.vertexSet \ M.vertices ⊆ {v | ∃ i, v ∈ ((exteriorPaths K) i).vertexSet} := by
  classical
  have hAll := graphCycle_six_cut_support S O.order A
  constructor
  · ext e
    constructor
    · rintro ⟨heS, heM⟩
      rw [hAll.1] at heS
      obtain ⟨j, hej⟩ := heS
      obtain ⟨z, rfl⟩ := K.index.surjective j
      cases z with
      | inl c =>
          rw [K.column_edge c] at hej
          obtain ⟨r, hr⟩ := hej
          exact (heM ⟨.vertical r c, hr⟩).elim
      | inr c => exact ⟨c, hej⟩
    · rintro ⟨c, he⟩
      refine ⟨?_, ?_⟩
      · rw [hAll.1]
        exact ⟨K.index (.inr c), he⟩
      · intro heM
        exact Set.disjoint_left.mp (K.exterior_grid_edges c) he heM
  · rintro v ⟨hvS, hvM⟩
    rw [hAll.2] at hvS
    obtain ⟨j, hvj⟩ := hvS
    obtain ⟨z, rfl⟩ := K.index.surjective j
    cases z with
    | inl c =>
        rw [K.column_vertex c] at hvj
        obtain ⟨r, hr⟩ := hvj
        exact (hvM ⟨.vertical r c, hr⟩).elim
    | inr c => exact ⟨c, hvj⟩


end Q23.Repair
#print axioms Q23.Repair.grid43_cut_exterior_support
