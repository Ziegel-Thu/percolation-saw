import RepairCombingSwitchNormalize
import RepairCombingSwitchGrid
import RepairCombingSwitchLift

namespace Q23.Repair

/-- Actual next-layer composition for §3 step 5: contact normalization in a
real quotient, the existing exact A/B/C grid splice, and a physical lift with
whole-trace control.  Original point contacts are never assumed.
-/
theorem annular_three_rail_switch
    (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G) (a s : ℕ)
    (R : RailedAnnulus A a s) (T : Set G.Vertex)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion) : ThreeRailSwitch R T := by
  intro b hroom S hS selected hthree hstraight
  obtain ⟨N⟩ := annular_switch_normalize R T hTout b hroom S hS selected hthree hstraight
  obtain ⟨choice, Q, hQ, hEdges, _hAvoid⟩ :=
    grid_four_by_three_reroute_exact N.terminals N.source N.grid N.source_terminal
      N.grid_vertices N.grid_edges N.grid_no_terminals
  obtain ⟨L, hL, htrace⟩ := annular_switch_lift_exact N choice Q hQ hEdges
  exact ⟨L, hL, CombingSwitch.afterSwitch selected N.chosen choice,
    CombingSwitch.afterSwitch_card selected N.chosen N.chosen_mem choice, htrace⟩

end Q23.Repair

#print axioms Q23.Repair.annular_three_rail_switch
