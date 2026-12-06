import RepairGridCut
import RepairGridSplice

namespace Q23.Repair

/-- Lemma 2.2: the cycle meets the *actual* subdivided grid in exactly the
three columns, both as vertices and as edges.  There are no grid terminals.
Every original edge outside the grid survives, and the new terminal cycle
avoids the crossing of the second row and second column.  No embedding or
planarity of the exterior graph is assumed. -/
theorem grid_four_by_three_reroute {G : FiniteMultigraph}
    (T : Set G.Vertex) (S : GraphCycle G) (M : Grid43Subdivision G)
    (hTerminal : TerminalCycle G T S)
    (hVertices : S.vertexSet ∩ M.vertices = M.columnVertices)
    (hEdges : S.edgeSet ∩ M.edges = M.columnEdges)
    (hNoTerminals : Disjoint T M.vertices) :
    ∃ S' : GraphCycle G,
      TerminalCycle G T S' ∧
      S.edgeSet \ M.edges ⊆ S'.edgeSet ∧
      M.forbidden ∉ S'.vertexSet := by
  obtain ⟨m, P, hExterior, hOutside, hCoverage⟩ :=
    grid43_cut_cycle_exterior T S M hTerminal hVertices hEdges hNoTerminals
  obtain ⟨choice, S', _hchoice, hEdges', hAvoid, hVertices'⟩ :=
    grid43_splice_exterior M m P hExterior
  refine ⟨S', ?_, ?_, hAvoid⟩
  · intro t ht
    obtain ⟨i, hi⟩ := hCoverage ht
    exact hVertices' i hi
  · intro e he
    rw [hEdges']
    exact Or.inl (by rw [hOutside] at he; exact he)

/-- Universal local rerouting interface consumed by the seven-layer argument;
its inputs concern an actual 4×3 subdivision, not arbitrary matching data. -/
def GridReroutingStatement : Prop :=
  ∀ {G : FiniteMultigraph} (T : Set G.Vertex) (S : GraphCycle G) (M : Grid43Subdivision G),
    TerminalCycle G T S → S.vertexSet ∩ M.vertices = M.columnVertices →
    S.edgeSet ∩ M.edges = M.columnEdges → Disjoint T M.vertices →
    ∃ S' : GraphCycle G, TerminalCycle G T S' ∧
      S.edgeSet \ M.edges ⊆ S'.edgeSet ∧ M.forbidden ∉ S'.vertexSet

end Q23.Repair

#print axioms Q23.Repair.grid43_matching_enumeration
#print axioms Q23.Repair.grid43_abc_lift
#print axioms Q23.Repair.grid_four_by_three_reroute
