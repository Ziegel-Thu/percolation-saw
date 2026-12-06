import RepairGridCutData
import RepairGridCutIntersection

namespace Q23.Repair

/-- Once the three real column slots have been identified, the remaining
three slots are grid-clear, by the ORIGINAL vertex/edge intersection equalities.
The witness slot is supplied by the preceding actual path-to-arc theorem. -/
theorem grid43_arc_partition_of_columns {G : FiniteMultigraph}
    (S : GraphCycle G) (M : Grid43Subdivision G)
    (hVertices : S.vertexSet ∩ M.vertices = M.columnVertices)
    (hEdges : S.edgeSet ∩ M.edges = M.columnEdges)
    (O : GridSixOrder S M) (A : SixCutArcs S O.order)
    (slot : Fin 3 → Fin 6)
    (hcolumns : ∀ c,
      (A.path (slot c)).vertexSet = oneColumnVertices M c ∧
      (A.path (slot c)).edgeSet = oneColumnEdges M c ∧
      ((O.label (slot c) = (c, false) ∧ O.label (sixCutNext (slot c)) = (c, true)) ∨
       (O.label (slot c) = (c, true) ∧ O.label (sixCutNext (slot c)) = (c, false)))) :
    Nonempty (GridArcPartition S M O A) := by
  classical
  -- The first endpoint label of a column slot records its column, regardless
  -- of the orientation of that column arc.
  have hslot_inj : Function.Injective slot := by
    intro c d hcd
    have hc : (O.label (slot c)).1 = c := by
      rcases (hcolumns c).2.2 with h | h <;> rw [h.1]
    have hd : (O.label (slot d)).1 = d := by
      rcases (hcolumns d).2.2 with h | h <;> rw [h.1]
    rw [hcd] at hc
    exact hc.symm.trans hd
  let col : Fin 3 ≃ {i : Fin 6 // i ∈ Set.range slot} :=
    Equiv.ofInjective slot hslot_inj
  have hrestcard : Fintype.card {i : Fin 6 // i ∉ Set.range slot} = 3 := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun i : Fin 6 => i ∈ Set.range slot))
    have hcol := Fintype.card_congr col
    simp only [Fintype.card_sum, Fintype.card_fin] at hsum hcol
    omega
  let rest : Fin 3 ≃ {i : Fin 6 // i ∉ Set.range slot} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hrestcard])
  let index : (Fin 3 ⊕ Fin 3) ≃ Fin 6 :=
    (col.sumCongr rest).trans (Equiv.sumCompl (fun i : Fin 6 => i ∈ Set.range slot))
  have hindex_col (c : Fin 3) : index (.inl c) = slot c := by
    rfl
  have hindex_rest (c : Fin 3) : index (.inr c) ∉ Set.range slot := by
    exact (rest c).2
  have hendpoint (x : Grid43End) : M.endpoint x ∈ M.vertices := by
    rcases x with ⟨c, b⟩
    cases b
    · refine ⟨.vertical 0 c, ?_⟩
      change M.node (0, c) ∈ (M.segment (.vertical 0 c)).vertexSet
      exact ⟨0, M.segment_start (.vertical 0 c)⟩
    · refine ⟨.vertical 2 c, ?_⟩
      change M.node (3, c) ∈ (M.segment (.vertical 2 c)).vertexSet
      exact ⟨Fin.last _, M.segment_finish (.vertical 2 c)⟩
  have hstart (i : Fin 6) : M.endpoint (O.label i) ∈ (A.path i).vertexSet := by
    rw [← O.at_marker i, ← A.start_eq i]
    exact ⟨0, rfl⟩
  have hfinish (i : Fin 6) : M.endpoint (O.label (sixCutNext i)) ∈
      (A.path i).vertexSet := by
    rw [← O.at_marker (sixCutNext i), ← A.finish_eq i]
    exact ⟨Fin.last _, rfl⟩
  have hcuts := graphCycle_six_cut_intersections S O.order A
  have hsupport := graphCycle_six_cut_support S O.order A
  have hclearV (i : Fin 6) (hi : i ∉ Set.range slot) :
      (A.path i).vertexSet ∩ M.vertices =
        {M.endpoint (O.label i), M.endpoint (O.label (sixCutNext i))} := by
    apply Set.ext
    intro v
    change (v ∈ (A.path i).vertexSet ∧ v ∈ M.vertices) ↔
      (v = M.endpoint (O.label i) ∨ v = M.endpoint (O.label (sixCutNext i)))
    constructor
    · intro hv
      have hvS : v ∈ S.vertexSet := by
        rw [hsupport.2]
        exact ⟨i, hv.1⟩
      have hvcol : v ∈ M.columnVertices := hVertices ▸ ⟨hvS, hv.2⟩
      obtain ⟨r, c, hvc⟩ := hvcol
      have hvslot : v ∈ (A.path (slot c)).vertexSet := by
        rw [(hcolumns c).1]
        exact ⟨r, hvc⟩
      have hne : i ≠ slot c := by
        intro h
        exact hi ⟨c, h.symm⟩
      rcases hcuts.2 i (slot c) hne v hv.1 hvslot with h | h
      · exact Or.inl (h.2.trans (O.at_marker i))
      · right
        calc
          v = S.vertex (O.order.position (slot c)) := h.2
          _ = M.endpoint (O.label (slot c)) := O.at_marker _
          _ = M.endpoint (O.label (sixCutNext i)) := by rw [h.1]
    · intro hv
      rcases hv with rfl | rfl
      · exact ⟨hstart i, hendpoint _⟩
      · exact ⟨hfinish i, hendpoint _⟩
  have hclearE (i : Fin 6) (hi : i ∉ Set.range slot) :
      Disjoint (A.path i).edgeSet M.edges := by
    apply Set.disjoint_left.mpr
    intro e hei heM
    have heS : e ∈ S.edgeSet := by
      rw [hsupport.1]
      exact ⟨i, hei⟩
    have hecol : e ∈ M.columnEdges := hEdges ▸ ⟨heS, heM⟩
    obtain ⟨r, c, hec⟩ := hecol
    have heslot : e ∈ (A.path (slot c)).edgeSet := by
      rw [(hcolumns c).2.1]
      exact ⟨r, hec⟩
    have hne : i ≠ slot c := by
      intro h
      exact hi ⟨c, h.symm⟩
    exact Set.disjoint_left.mp (hcuts.1 i (slot c) hne) hei heslot
  refine ⟨{ index := index
            column_vertex := ?_
            column_edge := ?_
            column_ends := ?_
            exterior_grid_vertices := ?_
            exterior_grid_edges := ?_ }⟩
  · intro c
    rw [hindex_col]
    exact (hcolumns c).1
  · intro c
    rw [hindex_col]
    exact (hcolumns c).2.1
  · intro c
    rw [hindex_col]
    exact (hcolumns c).2.2
  · intro c
    exact hclearV _ (hindex_rest c)
  · intro c
    exact hclearE _ (hindex_rest c)


end Q23.Repair
#print axioms Q23.Repair.grid43_arc_partition_of_columns
