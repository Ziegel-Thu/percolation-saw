import RepairDryWellPreparationPendantActualSplice
import RepairDryWellPreparationReplacementProjection
import RepairDryWellPreparationCropTight

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

private theorem replacement_old_support_same {Y : ActualConvexInputs C S}
    {K : PathLinkage Y.input.graph} (R : ReplacementProjection Y K)
    (T : Set G.Vertex) (hS : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk) :
    {e | ∃ i, e ∈ (R.path i).edgeSet} = {e | ∃ i, e ∈ (Y.branches.path i).edgeSet} := by
  calc
    _ = S.edgeSet ∩ D.drawing.localEdges :=
      Y.oldReplacement_edge_support T hS hT hout R.path
        (fun i => ⟨R.start_eq i,R.finish_eq i⟩) R.disjoint_paths R.all_vertices_closed
        (fun i => (R.edge_selected i).trans Y.input.selected_local)
    _ = _ := by
      ext e
      exact ⟨Y.branch_edge_cover e,fun ⟨i,hi⟩ => Y.branch_on_cycle i hi⟩

/-- Every same-pairing auxiliary linkage has exactly the original physical
edge set, including the forced pendant edges. -/
theorem ActualConvexInputs.auxiliary_edge_support_eq_of_samePairing
    (Y : ActualConvexInputs C S) (T : Set G.Vertex)
    (hS : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (K : PathLinkage Y.input.graph) (hK : SameLinkagePairing Y.linkage K) :
    {e | ∃ i, e ∈ (Y.linkage.path i).edgeSet} = {e | ∃ i, e ∈ (K.path i).edgeSet} := by
  obtain ⟨R⟩ := Y.exists_replacementProjection K hK
  exact (R.same_auxiliary_support_of_old_support (replacement_old_support_same R T hS hT hout)).symm

/-- No cost approximation: paired replacements in the actual auxiliary
graph have literally the same number of non-circle edges. -/
theorem ActualConvexInputs.linkage_cheapest
    (Y : ActualConvexInputs C S) (T : Set G.Vertex)
    (hS : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk) :
    CheapestPairedLinkage Y.cycles Y.linkage := by
  intro K hpair
  obtain ⟨R⟩ := Y.exists_replacementProjection K hpair
  exact (R.same_cost_of_old_support (replacement_old_support_same R T hS hT hout)).ge

/-- Actual cheap, tight, simple convexity input after restricting to the
old outermost circle. Includes the round auxiliary ambient, not an
assumption of planar embedding for the original exterior graph. -/
theorem exists_actualCheapestConvexInputs (C : NestedJordanCycles D r)
    (o : Fin r) (ho : o.val + 1 = r) (htight : TightCycles C) (S : GraphCycle G)
    (T : Set G.Vertex) (hS : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hG : SimpleFiniteGraph G) :
    ∃ Y : ActualConvexInputs (C.cropToOutermost o ho) S,
      TightCycles Y.cycles ∧ CheapestPairedLinkage Y.cycles Y.linkage ∧
      (∀ i, Y.ambient.drawing.vertexPoint (Y.linkage.path i).start ∉
        (Y.cycles.circle o).disk.closedDisk ∧
        Y.ambient.drawing.vertexPoint (Y.linkage.path i).finish ∉
        (Y.cycles.circle o).disk.closedDisk) := by
  let B := D.cropToDrawnDisk (C.circle o) (C.disks_in_disk o)
  let F := C.cropToOutermost o ho
  have hOut : ∀ t ∈ T, B.drawing.vertexPoint t ∉ B.disk.closedDisk :=
    fun t ht h => hout t ht (C.disks_in_disk _ h)
  have hExt : ∃ v ∈ S.vertexSet, B.drawing.vertexPoint v ∉ B.disk.closedDisk := by
    obtain ⟨t,ht⟩ := hT
    exact ⟨t,hS.1 ht,hOut t ht⟩
  obtain ⟨Y⟩ := exists_actualConvexInputs F S hExt hG
  refine ⟨Y,Y.tight (C.tight_cropToOutermost o ho htight),Y.linkage_cheapest T hS hT hOut,?_⟩
  exact Y.endpoints_outside

#print axioms ActualConvexInputs.auxiliary_edge_support_eq_of_samePairing
#print axioms ActualConvexInputs.linkage_cheapest
#print axioms exists_actualCheapestConvexInputs
end PendantGraphInput
end Q23.Repair
