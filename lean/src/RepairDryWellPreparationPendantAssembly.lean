import RepairDryWellPreparationPendantTight

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}

/-- All actual finite planar inputs to convexity except the only still
separate premise, cheapest paired linkage. Polygonal approximations or
artificial terminals outside the new drawing are not used. -/
structure ActualConvexInputs (C : NestedJordanCycles D r) (S : GraphCycle G) where
  branches : PathLinkage G
  branch_on_cycle : ∀ j, (branches.path j).edgeSet ⊆ S.edgeSet ∩ D.drawing.localEdges
  branch_closed : ∀ j, D.drawing.pathImage (branches.path j) ⊆ D.disk.closedDisk
  branch_ends : ∀ j, D.drawing.vertexPoint (branches.path j).start ∈ D.disk.boundary ∧
    D.drawing.vertexPoint (branches.path j).finish ∈ D.disk.boundary
  branch_edge_cover : ∀ e ∈ S.edgeSet ∩ D.drawing.localEdges,
    ∃ j, e ∈ (branches.path j).edgeSet
  branches_image : branches.image D.drawing = D.drawing.cycleImage S ∩ D.disk.closedDisk
  components : diskSegments (D.drawing.cycleImage S) D.disk =
    range (fun i => D.drawing.pathImage (branches.path i))
  arcs : D.disk.PendantArcs (fun v : BoundaryVertices D => D.drawing.vertexPoint v.val)
  ambient : LocalDiskEmbedding (ofClosedBranches C branches
    (fun j => (branch_on_cycle j).trans inter_subset_right) branch_ends).graph
  drawing_eq : ambient.drawing = (ofClosedBranches C branches
    (fun j => (branch_on_cycle j).trans inter_subset_right) branch_ends).drawing arcs
  ambient_contains : D.disk.closedDisk ⊆ ambient.disk.openDisk
  simple : SimpleFiniteGraph (ofClosedBranches C branches
    (fun j => (branch_on_cycle j).trans inter_subset_right) branch_ends).graph
  linkage : PathLinkage (ofClosedBranches C branches
    (fun j => (branch_on_cycle j).trans inter_subset_right) branch_ends).graph
  index : Fin branches.count ≃ Fin linkage.count
  has_leaves : ∀ j,
    (linkage.path (index j)).start = (ofClosedBranches C branches
      (fun j => (branch_on_cycle j).trans inter_subset_right) branch_ends).leafVertex (j,false) ∧
    (linkage.path (index j)).finish = (ofClosedBranches C branches
      (fun j => (branch_on_cycle j).trans inter_subset_right) branch_ends).leafVertex (j,true)
  clips : ∀ j, ambient.drawing.pathImage (linkage.path (index j)) ∩ D.disk.closedDisk =
      D.drawing.pathImage (branches.path j)

def ActualConvexInputs.input {C : NestedJordanCycles D r} {S : GraphCycle G}
    (Y : ActualConvexInputs C S) :=
  ofClosedBranches C Y.branches (fun j => (Y.branch_on_cycle j).trans inter_subset_right) Y.branch_ends

noncomputable def ActualConvexInputs.cycles {C : NestedJordanCycles D r} {S : GraphCycle G}
    (Y : ActualConvexInputs C S) : NestedJordanCycles Y.ambient r :=
  Y.input.liftNestedCycles Y.arcs C (fun _ h => Or.inl h) Y.ambient Y.drawing_eq Y.ambient_contains

theorem ActualConvexInputs.tight {C : NestedJordanCycles D r} {S : GraphCycle G}
    (Y : ActualConvexInputs C S) (htight : TightCycles C) : TightCycles Y.cycles :=
  Y.input.tight_liftNestedCycles Y.arcs C (fun _ h => Or.inl h) htight
    Y.ambient Y.drawing_eq Y.ambient_contains

theorem ActualConvexInputs.local_edges {C : NestedJordanCycles D r} {S : GraphCycle G}
    (Y : ActualConvexInputs C S) (e : Y.input.graph.Edge) : e ∈ Y.ambient.drawing.localEdges :=
  Y.drawing_eq.symm ▸ Y.input.drawing_all_edges Y.arcs e

theorem ActualConvexInputs.endpoints_outside {C : NestedJordanCycles D r} {S : GraphCycle G}
    (Y : ActualConvexInputs C S) (j : Fin Y.linkage.count) :
    Y.ambient.drawing.vertexPoint (Y.linkage.path j).start ∉ D.disk.closedDisk ∧
    Y.ambient.drawing.vertexPoint (Y.linkage.path j).finish ∉ D.disk.closedDisk := by
  obtain ⟨i,rfl⟩ := Y.index.surjective j
  rw [Y.drawing_eq,(Y.has_leaves i).1,(Y.has_leaves i).2]
  exact ⟨Y.input.drawing_leaf_outside Y.arcs _,Y.input.drawing_leaf_outside Y.arcs _⟩

theorem ActualConvexInputs.exact_linkage_clip {C : NestedJordanCycles D r} {S : GraphCycle G}
    (Y : ActualConvexInputs C S) :
    Y.linkage.image Y.ambient.drawing ∩ D.disk.closedDisk = Y.branches.image D.drawing := by
  ext p
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h₁
    obtain ⟨i,rfl⟩ := Y.index.surjective j
    exact mem_iUnion.mpr ⟨i,(Y.clips i) ▸ ⟨hj,h₂⟩⟩
  · intro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have hh : p ∈ Y.ambient.drawing.pathImage (Y.linkage.path (Y.index i)) ∩ D.disk.closedDisk :=
      (Y.clips i).symm ▸ hi
    exact ⟨mem_iUnion.mpr ⟨Y.index i,hh.1⟩,hh.2⟩

theorem ActualConvexInputs.whole_disc_segments {C : NestedJordanCycles D r} {S : GraphCycle G}
    (Y : ActualConvexInputs C S) :
    diskSegments (Y.linkage.image Y.ambient.drawing) D.disk =
      range (fun i => D.drawing.pathImage (Y.branches.path i)) := by
  unfold diskSegments at *
  rw [Y.exact_linkage_clip,Y.branches_image]
  exact Y.components

/-- Compose the exact graph, drawing, retained circles and disjoint linkage
before the unique-cycle splice proof. -/
theorem exists_actualConvexInputs (C : NestedJordanCycles D r) (S : GraphCycle G)
    (hExt : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk)
    (hG : SimpleFiniteGraph G) : Nonempty (ActualConvexInputs C S) := by
  obtain ⟨L,hE,hclosed,himg,hcov,hends,hcomp⟩ := croppedCycleBranches_full S hExt
  let P := ofClosedBranches C L (fun j => (hE j).trans inter_subset_right) hends
  let pos := fun v : BoundaryVertices D => D.drawing.vertexPoint v.val
  obtain ⟨A⟩ := D.disk.exists_pendantArcs pos
    (fun _ _ h => Subtype.ext (D.drawing.vertex_injective h)) (fun v => v.property)
  obtain ⟨B,hB,hD⟩ := P.exists_ambient_embedding A
  obtain ⟨K,Q,hK⟩ := exists_actual_pendantLinkage C L
    (fun j => (hE j).trans inter_subset_right) hends hclosed A
  refine ⟨⟨L,hE,hclosed,hends,hcov,himg,hcomp,A,B,hB,hD,P.graph_simple hG,K,Q,?_,?_⟩⟩
  · exact fun j => ⟨(hK j).1,(hK j).2.1⟩
  · intro j
    rw [hB]
    exact (hK j).2.2

#print axioms exists_actualConvexInputs
#print axioms ActualConvexInputs.tight
#print axioms ActualConvexInputs.endpoints_outside
#print axioms ActualConvexInputs.whole_disc_segments
end PendantGraphInput
end Q23.Repair
