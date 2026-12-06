import RepairCombingSwitchContract

namespace Q23.Repair

/-- §3 step 5 before switching: choose three consecutive USED rails, contract
their twelve complete contact paths, retain actual original edge routes and
record the source support.  In particular, this does not assume that the
uncontracted original graph contains a point-contact Grid43Subdivision.
-/
theorem annular_switch_normalize
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (T : Set G.Vertex)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a)
    (S : GraphCycle G) (hS : TerminalCycle G T S)
    (selected : Finset (Fin s)) (hthree : 3 ≤ selected.card)
    (hstraight : StraightInBand R b (by omega) S selected) :
    Nonempty (CombingSwitch.Normalization R T b hroom S selected) := by
  exact CombingSwitch.annular_switch_normalize_from_frame
    R T hTout b hroom S hS selected hthree hstraight

end Q23.Repair

#print axioms Q23.Repair.annular_switch_normalize
