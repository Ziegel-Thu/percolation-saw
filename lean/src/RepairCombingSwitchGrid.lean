import RepairGridCut
import RepairGridSplice

namespace Q23.Repair

/-- The actual A/B/C construction exposes its entire edge set.  This stronger
output is already proved by the old cut and splice modules; merely avoiding
one crossing would not suffice for the annular whole-trace assertion. -/
theorem grid_four_by_three_reroute_exact {G : FiniteMultigraph}
    (T : Set G.Vertex) (S : GraphCycle G) (M : Grid43Subdivision G)
    (hTerminal : TerminalCycle G T S)
    (hVertices : S.vertexSet ∩ M.vertices = M.columnVertices)
    (hEdges : S.edgeSet ∩ M.edges = M.columnEdges)
    (hNoTerminals : Disjoint T M.vertices) :
    ∃ (choice : Fin 3) (S' : GraphCycle G),
      TerminalCycle G T S' ∧
      S'.edgeSet = (S.edgeSet \ M.edges) ∪
        {e | ∃ i, e ∈ M.routeEdges (grid43ChoiceRoutes choice i)} ∧
      M.forbidden ∉ S'.vertexSet := by
  obtain ⟨m, P, hExterior, hOutside, hCoverage⟩ :=
    grid43_cut_cycle_exterior T S M hTerminal hVertices hEdges hNoTerminals
  obtain ⟨choice, S', _hchoice, hEdges', hAvoid, hVertices'⟩ :=
    grid43_splice_exterior M m P hExterior
  refine ⟨choice, S', ?_, ?_, hAvoid⟩
  · intro t ht
    obtain ⟨i, hi⟩ := hCoverage ht
    exact hVertices' i hi
  · rw [hEdges', hOutside]
    rfl

end Q23.Repair

#print axioms Q23.Repair.grid_four_by_three_reroute_exact
