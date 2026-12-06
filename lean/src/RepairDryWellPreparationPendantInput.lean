import RepairDryWellPreparationPendantGraph
import RepairDryWellPreparationEndpoints

open Set
namespace Q23.Repair
namespace PendantGraphInput

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}

/-- Actual retained edges and pendant attachments in the manuscript's
auxiliary graph. One Boolean leaf is created for each endpoint occurrence,
including both distinct leaves when a branch consists of one vertex. -/
def ofClosedBranches (C : NestedJordanCycles D r) (L : PathLinkage G)
    (hE : ∀ j, (L.path j).edgeSet ⊆ D.drawing.localEdges)
    (hends : ∀ j, D.drawing.vertexPoint (L.path j).start ∈ D.disk.boundary ∧
      D.drawing.vertexPoint (L.path j).finish ∈ D.disk.boundary) :
    PendantGraphInput D (Fin L.count × Bool) where
  selected := nestedCircleEdges C ∪ ⋃ j, (L.path j).edgeSet
  selected_local := by
    intro e he
    rcases he with he|he
    · obtain ⟨i,hi⟩ := mem_iUnion.mp he
      exact (C.circle i).edges_local hi
    · obtain ⟨i,hi⟩ := mem_iUnion.mp he
      exact hE i hi
  base x := if x.2 then (L.path x.1).finish else (L.path x.1).start
  side := Prod.snd
  base_boundary := by
    rintro ⟨i,b⟩
    cases b
    · exact (hends i).1
    · exact (hends i).2
  marked_injective := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have hbc : b = c := congrArg Prod.snd h
    subst c
    have hv : (if b then (L.path i).finish else (L.path i).start) =
        (if b then (L.path j).finish else (L.path j).start) := congrArg Prod.fst h
    have hij : i = j := by
      by_contra hn
      have hi : (if b then (L.path i).finish else (L.path i).start) ∈ (L.path i).vertexSet := by
        cases b
        · exact ⟨0,rfl⟩
        · exact ⟨Fin.last _,rfl⟩
      have hj : (if b then (L.path j).finish else (L.path j).start) ∈ (L.path j).vertexSet := by
        cases b
        · exact ⟨0,rfl⟩
        · exact ⟨Fin.last _,rfl⟩
      exact disjoint_left.mp (L.disjoint_vertices i j hn) hi (hv.symm ▸ hj)
    exact Prod.ext hij rfl

/-- Thus the actual maximal whole-disc branches admit the fully drawn
finite pendant graph, with exact edge selection and genuine degree-one
outside terminals. This does not assert cheapness of the extended paths. -/
theorem exists_actual_auxiliary_graph (C : NestedJordanCycles D r) (S : GraphCycle G)
    (hExt : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk)
    (hG : SimpleFiniteGraph G) :
    ∃ (L : PathLinkage G)
      (hE : ∀ j, (L.path j).edgeSet ⊆ S.edgeSet ∩ D.drawing.localEdges)
      (hends : ∀ j, D.drawing.vertexPoint (L.path j).start ∈ D.disk.boundary ∧
        D.drawing.vertexPoint (L.path j).finish ∈ D.disk.boundary),
      let P := ofClosedBranches C L (fun j => (hE j).trans inter_subset_right) hends
      ∃ (A : D.disk.PendantArcs (fun v : BoundaryVertices D => D.drawing.vertexPoint v.val))
        (B : LocalDiskEmbedding P.graph),
        B.drawing = P.drawing A ∧
        SimpleFiniteGraph P.graph ∧
        (∀ e, e ∈ B.drawing.localEdges) ∧
        (∀ i, B.drawing.vertexPoint (P.leafVertex i) ∉ D.disk.closedDisk) ∧
        D.disk.closedDisk ⊆ B.disk.openDisk ∧
        diskSegments (D.drawing.cycleImage S) D.disk =
          range (fun i => D.drawing.pathImage (L.path i)) := by
  obtain ⟨L,hE,_,_,_,hends,hcomp⟩ := croppedCycleBranches_full S hExt
  let P := ofClosedBranches C L (fun j => (hE j).trans inter_subset_right) hends
  let pos := fun v : BoundaryVertices D => D.drawing.vertexPoint v.val
  obtain ⟨A⟩ := D.disk.exists_pendantArcs pos
    (fun _ _ h => Subtype.ext (D.drawing.vertex_injective h)) (fun v => v.property)
  obtain ⟨B,hB,hBdisk⟩ := P.exists_ambient_embedding A
  refine ⟨L,hE,hends,A,B,hB,P.graph_simple hG,?_,?_,hBdisk,hcomp⟩ <;> rw [hB]
  · exact P.drawing_all_edges A
  · exact P.drawing_leaf_outside A

#print axioms ofClosedBranches
#print axioms exists_actual_auxiliary_graph
end PendantGraphInput
end Q23.Repair
