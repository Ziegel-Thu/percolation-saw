import RepairCombingSwitchFrameCore
import RepairAnnularWorkFrameOrder
import RepairAnnularWorkFrameHorizontalArcs
import RepairAnnularWorkFrameSource

namespace Q23.Repair.CombingSwitch
/-- The geometric frame extraction: connected contacts are converted into
actual subpaths and three consecutive used rails are read in their common
circular order.  This is before any graph contraction or A/B/C switching. -/
theorem annular_switch_frame
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a)
    (S : GraphCycle G) (selected : Finset (Fin s)) (hthree : 3 ≤ selected.card)
    (hstraight : StraightInBand R b (by omega) S selected) :
    Nonempty (Frame R b hroom S selected) := by
  apply original_frame_after_compiled_split R b hroom ?_ (actual_work_vertical_gaps R b hroom)
    (actual_work_source_support R b hroom) S selected hthree hstraight
  intro U hU
  obtain ⟨order⟩ := actual_work_horizontal_order R b hroom U hU
  exact actual_work_horizontal_gaps order


end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.annular_switch_exterior_trace
#print axioms Q23.Repair.CombingSwitch.Frame.contact_avoids_deep
#print axioms Q23.Repair.CombingSwitch.Frame.contact_disjoint
#print axioms Q23.Repair.CombingSwitch.Frame.horizontal_trace
#print axioms Q23.Repair.CombingSwitch.Frame.terminals_disjoint

#print axioms Q23.Repair.CombingSwitch.annular_switch_vertical_traces

#print axioms Q23.Repair.CombingSwitch.annular_switch_frame
