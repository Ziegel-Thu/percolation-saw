import RepairCombedDiskAcceptance
import RepairCombedProtectedJoin
import RepairCombedProtectedEmbeddingMap

namespace Q23.Repair

/-- Stage gate after the real geometry and crossing proofs, before installing
the original theorem name. Only construction of the protected finite lattice
graph, including initial cycle and ghost/midpoint bookkeeping, remains an
explicit argument here. -/
theorem combed_protected_builder_of_graph
    (build : ∀ {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex}
      {P : RepairWalk v} {e : Edge}, e ∈ defectEdges ω P.2 →
      ∀ C : CombedBandChoice ω A n v P e, Nonempty (CombedProtectedGraph C)) :
    CombedProtectedBuilder :=
  combedProtectedBuilder_from_finite_lattice @build (fun K => ⟨K.geometry,rfl⟩)

end Q23.Repair
#print axioms Q23.Repair.combed_protected_builder_of_graph
