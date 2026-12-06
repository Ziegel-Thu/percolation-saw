import RepairCombingCutDecomposition

open Set

namespace Q23.Repair

/-- Crop the original local drawing to an actual drawn cycle, keeping the same
graph, so uniqueness of the spanning cycle is unaffected. In particular, an
edge of the old graph incident to a strictly interior vertex cannot escape
across the new boundary. -/
def LocalDiskEmbedding.cropToDrawnDisk {G : FiniteMultigraph}
    (D : LocalDiskEmbedding G) (B : EmbeddedJordanCycle D.drawing)
    (hB : B.disk.closedDisk ⊆ D.disk.closedDisk) : LocalDiskEmbedding G where
  disk := B.disk
  drawing := D.drawing.restrictClosedDisk B.disk
  edges_in_disk := by
    intro e he
    rw [D.drawing.restrictClosedDisk_edgeImage_eq B.disk e he]
    exact he.2
  interior_complete := by
    intro v hv e hi
    have hv' : D.drawing.vertexPoint v ∈ D.disk.openDisk := by
      rw [← D.disk.interior_closedDisk_eq_openDisk]
      apply interior_mono hB
      rwa [B.disk.interior_closedDisk_eq_openDisk]
    have hl := D.interior_complete v hv' e hi
    exact ⟨hl, B.edgeImage_subset_closed_of_incident_inside e hl hi hv⟩

/-- Every member of the original nested family survives the crop to its
chosen outermost member. -/
def NestedJordanCycles.cropToOutermost {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {r : ℕ} (C : NestedJordanCycles D r)
    (o : Fin r) (ho : o.val + 1 = r) :
    NestedJordanCycles (D.cropToDrawnDisk (C.circle o) (C.disks_in_disk o)) r where
  circle i := (C.circle i).restrictToClosedDisk (C.circle o).disk (by
    by_cases h : i = o
    · subst i
      exact Subset.rfl
    · have hlt : i.val < o.val := by
        have hne : i.val ≠ o.val := fun e => h (Fin.ext e)
        have hi := i.isLt
        omega
      exact (C.nesting i o hlt).trans (combing_openDisk_subset_closedDisk (C.circle o).disk))
  nesting := C.nesting
  vertices_disjoint := C.vertices_disjoint
  disks_in_disk := by
    intro i
    by_cases h : i = o
    · subst i
      exact Subset.rfl
    · have hlt : i.val < o.val := by
        have hne : i.val ≠ o.val := fun e => h (Fin.ext e)
        have hi := i.isLt
        omega
      exact (C.nesting i o hlt).trans (combing_openDisk_subset_closedDisk (C.circle o).disk)

#print axioms LocalDiskEmbedding.cropToDrawnDisk
#print axioms NestedJordanCycles.cropToOutermost
end Q23.Repair
