import RepairDryWellPreparationExactAssembly

namespace Q23.Repair
open Set PendantGraphInput

/-- Exact unchanged tight-convex dry-well preparation interface. The
explicit convexity premise is Proposition 2.4, not a supplied dry well or
unproved geometric transfer. This module does not import RepairDisk. -/
theorem dryWell_preparation_of_tight_convex_actual
    (hconvex : ∀ (G : FiniteMultigraph) (D : LocalDiskEmbedding G) (m : ℕ)
      (C : NestedJordanCycles D (m+1)) (L : PathLinkage G),
      SimpleFiniteGraph G → (∀ e : G.Edge, e ∈ D.drawing.localEdges) → TightCycles C →
      (∀ i, D.drawing.vertexPoint (L.path i).start ∉
        (C.circle ⟨m,Nat.lt_succ_self m⟩).disk.closedDisk ∧
        D.drawing.vertexPoint (L.path i).finish ∉
        (C.circle ⟨m,Nat.lt_succ_self m⟩).disk.closedDisk) →
      CheapestPairedLinkage C L → ConvexLinkage C L)
    {G : FiniteMultigraph} (D : LocalDiskEmbedding G) (T : Set G.Vertex)
    (S : GraphCycle G) (r : ℕ) (C : NestedJordanCycles D r)
    (htight : TightCycles C) (hsimple : SimpleFiniteGraph G) (hS : UniqueSpanningCycle G T S)
    (hT : T.Nonempty) (hout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 2 ≤ r) :
    ∃ (H : FiniteMultigraph) (D' : LocalDiskEmbedding H) (T' : Set H.Vertex)
      (W : DryWell D' T' (r-1)), H.vertexCount ≤ G.vertexCount := by
  cases r with
  | zero => omega
  | succ m =>
    let o : Fin (m+1) := ⟨m,Nat.lt_succ_self m⟩
    let z : Fin (m+1) := ⟨0,Nat.zero_lt_succ m⟩
    have hop : 0 < o.val := by dsimp [o]; omega
    obtain ⟨Y,hTight,hCheap,hEnds⟩ :=
      exists_actualCheapestConvexInputs C o rfl htight S T hS hT hout hsimple
    have hCvx : ConvexLinkage Y.cycles Y.linkage :=
      hconvex _ Y.ambient m Y.cycles Y.linkage Y.simple Y.local_edges hTight hEnds hCheap
    have hOutCrop : ∀ t ∈ T,
        (D.cropToDrawnDisk (C.circle o) (C.disks_in_disk o)).drawing.vertexPoint t ∉
          (D.cropToDrawnDisk (C.circle o) (C.disks_in_disk o)).disk.closedDisk :=
      fun t ht h => hout t ht (C.disks_in_disk o h)
    exact dryWell_of_actual_cropped_convex Y o z rfl rfl hop rfl hCvx T hS hT hOutCrop hsimple

#print axioms dryWell_preparation_of_tight_convex_actual
end Q23.Repair
