import RepairDryWellHorizontalRows
import RepairDryWellBranching

open Set
namespace Q23.Repair

private theorem grid_node_mem_columnVertices {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (r : Fin 4) (c : Fin 3) :
    M.node (r,c) ∈ M.columnVertices := by
  by_cases hr : r.val < 3
  · let s : Fin 3 := ⟨r.val,hr⟩
    have he : s.castSucc = r := Fin.ext rfl
    have e := M.segment_start (.vertical s c)
    change (M.segment (.vertical s c)).start = M.node (s.castSucc,c) at e
    rw [he] at e
    exact ⟨s,c,0,e⟩
  · let s : Fin 3 := 2
    have he : s.succ = r := Fin.ext (by
      have := r.isLt
      change 3 = r.val
      omega)
    have e := M.segment_finish (.vertical s c)
    change (M.segment (.vertical s c)).finish = M.node (s.succ,c) at e
    rw [he] at e
    exact ⟨s,c,Fin.last (M.segment (.vertical s c)).length,e⟩

/-- The exact rerouting certificate assembled from the real geometric row
halves. For an extra vertex only the physically chosen row containing it
is inspected; every endpoint of either piece is already on a column. -/
theorem DryWell.sideGrid_of_actual_rows_labelled {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i j k : Fin W.legCount) (left : Bool)
    (level : Fin 4 → Fin w) (frame : Grid43Subdivision G)
    (row : ∀ r : Fin 4, DryWellRowHalf W i j k (level r) left)
    (h₀ : ∀ r : Fin 4, frame.segment (.horizontal r 0) = (row r).first)
    (h₁ : ∀ r : Fin 4, frame.segment (.horizontal r 1) = (row r).second)
    (hlev : ∀ r : Fin 4, (level r).val ≤ (W.level i).val + 6)
    (hcol : frame.columnEdges ⊆ W.spanning.edgeSet)
    (hInside : ∀ v ∈ frame.columnVertices, D.drawing.vertexPoint v ∈ D.disk.openDisk) :
    ∃ A : DryWellSideGrid W i j k, A.mesh = frame := by
  have ep (r : Fin 4) : ({(row r).first.start,(row r).first.finish,(row r).second.finish} :
      Set G.Vertex) ⊆ frame.columnVertices := by
    intro v hv
    rcases hv with hv|hv|hv
    · have ht := frame.segment_start (.horizontal r 0)
      change (frame.segment (.horizontal r 0)).start = frame.node (r,0) at ht
      rw [h₀] at ht
      exact (ht.symm.trans hv.symm) ▸ grid_node_mem_columnVertices frame r 0
    · have ht := frame.segment_finish (.horizontal r 0)
      change (frame.segment (.horizontal r 0)).finish = frame.node (r,1) at ht
      rw [h₀] at ht
      exact (ht.symm.trans hv.symm) ▸ grid_node_mem_columnVertices frame r 1
    · have ht := frame.segment_finish (.horizontal r 1)
      change (frame.segment (.horizontal r 1)).finish = frame.node (r,2) at ht
      rw [h₁] at ht
      exact (ht.symm.trans (mem_singleton_iff.mp hv).symm) ▸ grid_node_mem_columnVertices frame r 2
  have extract (v : G.Vertex) (hv : v ∈ frame.vertices) (hn : v ∉ frame.columnVertices) :
      ∃ r : Fin 4, v ∈ ((row r).first).vertexSet ∪ ((row r).second).vertexSet := by
    obtain ⟨s,hs⟩ := hv
    cases s with
    | vertical r c => exact (hn ⟨r,c,hs⟩).elim
    | horizontal r c =>
      fin_cases c
      · exact ⟨r,Or.inl (h₀ r ▸ hs)⟩
      · exact ⟨r,Or.inr (h₁ r ▸ hs)⟩
  have realExtra (v : G.Vertex) (hv : v ∈ frame.vertices) (hn : v ∉ frame.columnVertices) :
      ∃ q : Fin w, q.val ≤ (W.level i).val + 6 ∧ v ∈ (W.cycles.circle q).cycle.vertexSet ∧
        v ∉ (W.leg i).vertexSet ∧ v ∉ (W.leg j).vertexSet ∧ v ∉ (W.leg k).vertexSet ∧
        D.drawing.vertexPoint v ∈ W.ordinarySide i ∧
        D.drawing.vertexPoint v ∉ W.ordinarySide k := by
    obtain ⟨r,hr⟩ := extract v hv hn
    exact ⟨level r,hlev r,(row r).extra v hr (fun h => hn (ep r h))⟩
  refine ⟨{
    mesh := frame
    column_in_source := hcol
    row_outside_source := ?_
    grid_in_disk := ?_
    extra_contact := ?_ },rfl⟩
  · intro r c
    fin_cases c
    · change Disjoint (frame.segment (.horizontal r 0)).edgeSet W.spanning.edgeSet
      rw [h₀]
      exact (W.circle_edges_unused (level r)).mono_left (row r).first_circle
    · change Disjoint (frame.segment (.horizontal r 1)).edgeSet W.spanning.edgeSet
      rw [h₁]
      exact (W.circle_edges_unused (level r)).mono_left (row r).second_circle
  · intro v hv
    by_cases h : v ∈ frame.columnVertices
    · exact hInside v h
    · obtain ⟨q,_,hq,_,_,_,_,_⟩ := realExtra v hv h
      have hm := ((W.cycles.circle q).mem_boundary_iff_vertex _).mpr hq
      rw [(W.cycles.circle q).disk.boundary_eq_closed_sdiff_open] at hm
      exact W.cycles_strictly_inside q hm.1
  · intro v hv hn
    obtain ⟨q,hq,hv',hi,hj,hk,hvI,hvK⟩ := realExtra v hv hn
    exact ⟨⟨q,hq,hv'⟩,hi,hj,hk,hvI,hvK⟩

theorem DryWell.sideGrid_of_actual_rows {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i j k : Fin W.legCount) (left : Bool)
    (level : Fin 4 → Fin w) (frame : Grid43Subdivision G)
    (row : ∀ r : Fin 4, DryWellRowHalf W i j k (level r) left)
    (h₀ : ∀ r : Fin 4, frame.segment (.horizontal r 0) = (row r).first)
    (h₁ : ∀ r : Fin 4, frame.segment (.horizontal r 1) = (row r).second)
    (hlev : ∀ r : Fin 4, (level r).val ≤ (W.level i).val + 6)
    (hcol : frame.columnEdges ⊆ W.spanning.edgeSet)
    (hInside : ∀ v ∈ frame.columnVertices, D.drawing.vertexPoint v ∈ D.disk.openDisk) :
    Nonempty (DryWellSideGrid W i j k) := by
  obtain ⟨A,_⟩ := W.sideGrid_of_actual_rows_labelled i j k left level frame row h₀ h₁ hlev hcol hInside
  exact ⟨A⟩

#print axioms DryWell.sideGrid_of_actual_rows_labelled
#print axioms DryWell.sideGrid_of_actual_rows
end Q23.Repair
