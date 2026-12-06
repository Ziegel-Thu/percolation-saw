import RepairCombedProtectedGraphAssembly
import RepairCombedProtectedRecoverInitial

namespace Q23.Repair

/-- The manuscript's actual finite augmentation: the old path, every open
inner bond, one midpoint per exterior step, and the virtual closure. -/
theorem actual_combed_protected_graph {ω : Environment} {A : ℝ} {n : ℕ}
    {v : Vertex} {P : RepairWalk v} {e : Edge}
    (he : e ∈ defectEdges ω P.2) (C : CombedBandChoice ω A n v P e) :
    Nonempty (CombedProtectedGraph C) := by
  have hp := ProtectedBuild.repair_length_positive he
  exact ⟨ProtectedBuild.assemble C hp (ProtectedBuild.initial_cycle hp)⟩

end Q23.Repair
#print axioms Q23.Repair.actual_combed_protected_graph
