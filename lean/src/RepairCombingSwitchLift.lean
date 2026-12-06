import RepairCombingSwitchLiftPaths
import RepairCombingSwitchTrace

namespace Q23.Repair

/-- Lift the PARTICULAR quotient A/B/C cycle through actual branch paths.
The exact edge equation, together with the normalization's segment/exterior
trace equations, must imply the full geometric trace after three more layers.
No lifted original cycle or straightened output is supplied as an input.
-/
theorem annular_switch_lift_exact
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {T : Set G.Vertex}
    {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
    {S : GraphCycle G} {selected : Finset (Fin s)}
    (N : CombingSwitch.Normalization R T b hroom S selected)
    (choice : Fin 3) (Q : GraphCycle N.graph)
    (hQ : TerminalCycle N.graph N.terminals Q)
    (hEdges : Q.edgeSet = (N.source.edgeSet \ N.grid.edges) ∪
      {e | ∃ i, e ∈ N.grid.routeEdges (grid43ChoiceRoutes choice i)}) :
    ∃ L : GraphCycle G, TerminalCycle G T L ∧
      StraightInBand R (b + 3) (by omega) L
        (CombingSwitch.afterSwitch selected N.chosen choice) := by
  obtain ⟨L, hL⟩ := CombingSwitch.simple_cycle_lift N.model Q
  refine ⟨L, CombingSwitch.lift_terminal_cycle N Q L hQ hL, ?_⟩
  unfold StraightInBand
  rw [CombingSwitch.lift_trace_eq N.model A.drawing Q L hL _ N.branches_localized]
  exact CombingSwitch.switch_edgeTrace N choice Q hEdges

end Q23.Repair

#print axioms Q23.Repair.annular_switch_lift_exact
