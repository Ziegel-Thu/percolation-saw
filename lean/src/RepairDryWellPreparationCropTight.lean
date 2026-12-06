import RepairDryWellPreparationCrop

open Set
namespace Q23.Repair

private theorem graphImage_restrictClosed_eq {G : FiniteMultigraph} (d : LocalDrawing G)
    (B : JordanDisk) (V : Set G.Vertex) (E : Set G.Edge)
    (h : E ⊆ (d.restrictClosedDisk B).localEdges) :
    (d.restrictClosedDisk B).graphImage V E = d.graphImage V E := by
  unfold LocalDrawing.graphImage
  apply congrArg (d.vertexPoint '' V ∪ ·)
  apply iUnion_congr
  intro e
  apply iUnion_congr
  intro he
  exact d.restrictClosedDisk_edgeImage_eq B e (h he)

/-- Cropping does not create a new inner chord or new intermediate circle:
all cropped arcs are the identical original physical arcs. -/
theorem NestedJordanCycles.tight_cropToOutermost {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {r : ℕ} (C : NestedJordanCycles D r)
    (o : Fin r) (ho : o.val + 1 = r) (ht : TightCycles C) :
    TightCycles (C.cropToOutermost o ho) := by
  let B := (C.circle o).disk
  let d' := D.drawing.restrictClosedDisk B
  constructor
  · intro i hi p hE hpos hne hs hf hp
    have hEdges : p.edgeSet ⊆ d'.localEdges := hE
    have himg : d'.pathImage p = D.drawing.pathImage p :=
      graphImage_restrictClosed_eq D.drawing B p.vertexSet p.edgeSet hEdges
    change d'.pathInterior p ⊆ (C.circle i).disk.openDisk at hp
    unfold LocalDrawing.pathInterior at hp
    rw [himg] at hp
    exact ht.1 i hi p (fun e he => (hEdges he).1) hpos hne hs hf hp
  · intro i j hij R hR hi hj
    have hEdges : R.cycle.edgeSet ⊆ d'.localEdges := R.edges_local
    have himg : d'.cycleImage R.cycle = D.drawing.cycleImage R.cycle :=
      graphImage_restrictClosed_eq D.drawing B R.cycle.vertexSet R.cycle.edgeSet hEdges
    have hJ : D.drawing.cycleImage R.cycle = R.disk.boundary :=
      himg.symm.trans R.image_eq_boundary
    let R' : EmbeddedJordanCycle D.drawing :=
      ⟨R.cycle,R.disk,fun e he => (hEdges he).1,hJ⟩
    change d'.cycleImage R.cycle ⊆
      (C.circle j).disk.closedDisk \ (C.circle i).disk.closedDisk at hR
    rw [himg] at hR
    exact ht.2 i j hij R' hR hi hj

#print axioms NestedJordanCycles.tight_cropToOutermost
end Q23.Repair
