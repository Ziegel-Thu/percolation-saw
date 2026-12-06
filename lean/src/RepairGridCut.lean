import RepairGridCutOrder
import RepairGridCutColumns
import RepairGridCutMatching
import RepairGridCutSupport

namespace Q23.Repair

/-- Actual composition DRAFT under ORIGINAL inputs, not a new conditional target.
All required local geometry is produced by child nodes; none is added as a
hypothesis. The final support→terminal step is immediate from hNoTerminals. -/
theorem grid43_cut_cycle_exterior {G : FiniteMultigraph}
    (T : Set G.Vertex) (S : GraphCycle G) (M : Grid43Subdivision G)
    (hTerminal : TerminalCycle G T S)
    (hVertices : S.vertexSet ∩ M.vertices = M.columnVertices)
    (hEdges : S.edgeSet ∩ M.edges = M.columnEdges)
    (hNoTerminals : Disjoint T M.vertices) :
    ∃ (m : Grid43Matching) (P : Fin 3 → GraphPath G),
      Grid43ExteriorLinkage M m P ∧
      S.edgeSet \ M.edges = {e | ∃ i, e ∈ (P i).edgeSet} ∧
      T ⊆ {v | ∃ i, v ∈ (P i).vertexSet} := by
  obtain ⟨O⟩ := grid43_cycle_endpoint_order S M hVertices
  obtain ⟨A⟩ := graphCycle_cut_at_six S O.order
  obtain ⟨K⟩ := grid43_cut_arc_classification S M hVertices hEdges O A
  have hMatch := grid43_cut_exterior_matching S M O A K
  have hDisjoint := grid43_cut_exterior_disjoint S M O A K
  obtain ⟨hOutside, hCover⟩ := grid43_cut_exterior_support S M O A K
  refine ⟨exteriorMatching K, exteriorPaths K, ?_, hOutside, ?_⟩
  · refine ⟨hMatch, ?_, K.exterior_grid_vertices, K.exterior_grid_edges, hDisjoint⟩
    intro i
    exact ⟨(A.start_eq _).trans (O.at_marker _),
      (A.finish_eq _).trans (O.at_marker _)⟩
  · intro t ht
    apply hCover
    exact ⟨hTerminal ht, fun htM => Set.disjoint_left.mp hNoTerminals ht htM⟩


end Q23.Repair

#print axioms Q23.Repair.grid43_cut_cycle_exterior
