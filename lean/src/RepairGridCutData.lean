import RepairGridData
import RepairCycleCut

namespace Q23.Repair

/-- Markers are EXACTLY the six top/bottom column endpoints, reordered along S. -/
structure GridSixOrder {G : FiniteMultigraph} (S : GraphCycle G)
    (M : Grid43Subdivision G) where
  order : SixCutOrder S
  label : Fin 6 ≃ Grid43End
  at_marker : ∀ i, S.vertex (order.position i) = M.endpoint (label i)

def oneColumnVertices {G : FiniteMultigraph} (M : Grid43Subdivision G) (c : Fin 3) :
    Set G.Vertex := {v | ∃ r : Fin 3, v ∈ (M.segment (.vertical r c)).vertexSet}
def oneColumnEdges {G : FiniteMultigraph} (M : Grid43Subdivision G) (c : Fin 3) :
    Set G.Edge := {e | ∃ r : Fin 3, e ∈ (M.segment (.vertical r c)).edgeSet}

/-- Local arc classification only. No matching, global outside equality,
terminal coverage, or assembled target cycle is stored as a field. -/
structure GridArcPartition {G : FiniteMultigraph} (S : GraphCycle G)
    (M : Grid43Subdivision G) (O : GridSixOrder S M) (A : SixCutArcs S O.order) where
  index : (Fin 3 ⊕ Fin 3) ≃ Fin 6
  column_vertex : ∀ c, (A.path (index (.inl c))).vertexSet = oneColumnVertices M c
  column_edge : ∀ c, (A.path (index (.inl c))).edgeSet = oneColumnEdges M c
  column_ends : ∀ c,
    (O.label (index (.inl c)) = (c, false) ∧
      O.label (sixCutNext (index (.inl c))) = (c, true)) ∨
    (O.label (index (.inl c)) = (c, true) ∧
      O.label (sixCutNext (index (.inl c))) = (c, false))
  exterior_grid_vertices : ∀ c,
    (A.path (index (.inr c))).vertexSet ∩ M.vertices =
      {M.endpoint (O.label (index (.inr c))),
        M.endpoint (O.label (sixCutNext (index (.inr c))))}
  exterior_grid_edges : ∀ c, Disjoint (A.path (index (.inr c))).edgeSet M.edges

def exteriorMatching {G : FiniteMultigraph} {S : GraphCycle G}
    {M : Grid43Subdivision G} {O : GridSixOrder S M} {A : SixCutArcs S O.order}
    (K : GridArcPartition S M O A) : Grid43Matching := fun c =>
  (O.label (K.index (.inr c)), O.label (sixCutNext (K.index (.inr c))))

def exteriorPaths {G : FiniteMultigraph} {S : GraphCycle G}
    {M : Grid43Subdivision G} {O : GridSixOrder S M} {A : SixCutArcs S O.order}
    (K : GridArcPartition S M O A) : Fin 3 → GraphPath G :=
  fun c => A.path (K.index (.inr c))


end Q23.Repair
