import RepairCircleFrontierPolygon
import Q23LatticeArc

namespace Q23.Repair
open Set

private theorem frontier_cycleNext_rotate {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cycleNext n hn i = finRotate n i := by
  apply Fin.ext
  rw [finRotate_val_if_last]
  change (i.val+1)%n = _
  split_ifs with h
  · rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have hi := i.isLt; omega)

/-- The real lattice polygon certified by the circle argument has a
parameterized Jordan disk with exactly its physical unit-segment boundary. -/
theorem CertifiedFrontierPolygon.exists_disk
    {x : Vertex} {L : ℕ} {ω : Environment} {S : CircleFaceSeparator x L ω}
    (P : CertifiedFrontierPolygon S) :
    ∃ D : JordanDisk, P.trace = D.boundary := by
  let v := frontierSrc ∘ P.cycle.edge
  have hadj (i : Fin P.cycle.length) :
      latticeAdj (v i) (v (cycleNext P.cycle.length (by have := P.length_ge_four; omega) i)) := by
    unfold v
    rw [frontier_cycleNext_rotate]
    change latticeAdj (frontierSrc (P.cycle.edge i))
      (frontierSrc (P.cycle.edge (finRotate P.cycle.length i)))
    rw [← P.cycle.joins]
    exact frontierAdjacent _
  obtain ⟨D,hD⟩ := Q23.External.latticeCycle_jordanDisk
    (by have := P.length_ge_four; omega) v P.cycle.vertex_injective hadj
  refine ⟨D,?_⟩
  rw [hD]
  ext p
  apply exists_congr
  intro i
  change p ∈ frontierSegment (P.cycle.edge i) ↔
    p ∈ segment ℝ (endpointVertexPoint (frontierSrc (P.cycle.edge i)))
      (endpointVertexPoint (frontierSrc (P.cycle.edge _)))
  rw [frontier_cycleNext_rotate,← P.cycle.joins]
  rfl

#print axioms CertifiedFrontierPolygon.exists_disk
end Q23.Repair
