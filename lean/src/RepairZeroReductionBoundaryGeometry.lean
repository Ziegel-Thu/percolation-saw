import RepairZeroReductionAmbientGlue
import RepairZeroReductionAmbientCollar
import RepairJordanProtectedHomeomorph

open Set
namespace Q23.Repair.Normalization

/-- Real geometric realization of the computed zero-cost quotient,
including branches touching the original outer boundary. The intervening
collar, collapse and protected-point realignment all concern the actual
input drawing. -/
theorem computed_zero_reduction_ambient_drawing
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G}
    (P : PhysicalPiecePartition C S) (A : SpanningSeams P)
    (K : ∀ i : Fin r, CircleOrderCertificate P i)
    (v : G.Vertex) (hvS : v ∈ S.vertexSet) (hr : 0 < r)
    (hvin : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk) :
    Nonempty (ComputedQuotientDrawing P A K v hvS) := by
  classical
  let Ext := outsideVertexMarks (D := D) (S := S)
  have hExt : Ext.Finite := outsideVertexMarks_finite (D := D) (S := S)
  have hOldAvoid : Disjoint Ext D.disk.closedDisk := by
    apply disjoint_left.mpr
    rintro _ ⟨u,⟨_,hn⟩,rfl⟩ hp
    exact hn hp
  have hvOld : D.drawing.vertexPoint v ∈ D.disk.openDisk := by
    let i : Fin r := ⟨0,hr⟩
    have hSub : (C.circle i).disk.openDisk ⊆ D.disk.openDisk := by
      rw [← (C.circle i).disk.interior_closedDisk_eq_openDisk,← D.disk.interior_closedDisk_eq_openDisk]
      exact interior_mono (C.disks_in_disk i)
    exact hSub (hvin i rfl)
  refine exists_computed_drawing_from_collar_and_alignment P A K v hvS hr hvin ?_ ?_
  · exact D.disk.exists_finite_contact_expansion (boundaryMarks P) Ext
      (boundaryMarks_finite P) (boundaryMarks_subset P) hExt hOldAvoid
  · intro J hvJ hAvoidJ
    have hh (x : Plane) (hx : x ∈ hExt.toFinset) : x ∉ J.closedDisk ∧ x ∉ D.disk.closedDisk := by
      have h : x ∈ Ext := hExt.mem_toFinset.mp hx
      exact ⟨disjoint_left.mp hAvoidJ h,disjoint_left.mp hOldAvoid h⟩
    obtain ⟨e,he,he_v,he_out⟩ :=
      J.exists_protected_homeomorph D.disk (D.drawing.vertexPoint v) hvJ hvOld hExt.toFinset hh
    refine ⟨e,he,?_⟩
    intro x hx
    rcases hx with h|h
    · exact he_out x (hExt.mem_toFinset.mpr h)
    · have h' : x = D.drawing.vertexPoint v := mem_singleton_iff.mp h
      simpa only [h'] using he_v

#print axioms computed_zero_reduction_ambient_drawing
end Q23.Repair.Normalization
