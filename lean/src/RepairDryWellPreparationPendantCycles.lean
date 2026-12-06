import RepairDryWellPreparationPendantLinkage

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {I : Type} [Finite I]
variable (P : PendantGraphInput D I)
variable (A : D.disk.PendantArcs (fun v : BoundaryVertices D => D.drawing.vertexPoint v.val))

noncomputable def liftOldCycle (Q : GraphCycle G) (hE : Q.edgeSet ⊆ P.selected)
    (hV : ∀ v ∈ Q.vertexSet, D.drawing.vertexPoint v ∈ D.disk.closedDisk) : GraphCycle P.graph where
  length := Q.length
  length_ge_two := Q.length_ge_two
  vertex i := P.oldVertex ⟨Q.vertex i,hV _ ⟨i,rfl⟩⟩
  edge i := P.oldEdge ⟨Q.edge i,hE ⟨i,rfl⟩⟩
  vertex_injective := fun _ _ h => Q.vertex_injective (congrArg Subtype.val (P.oldVertex_injective h))
  edge_injective := by
    intro a b h
    apply Q.edge_injective
    exact congrArg Subtype.val (Sum.inl.inj (P.edgeCode.injective h))
  incidence := by
    intro i
    unfold FiniteMultigraph.Incident
    rw [P.src_old,P.dst_old]
    rcases Q.incidence i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨congrArg P.oldVertex (Subtype.ext h₁),congrArg P.oldVertex (Subtype.ext h₂)⟩
    · exact Or.inr ⟨congrArg P.oldVertex (Subtype.ext h₁),congrArg P.oldVertex (Subtype.ext h₂)⟩

theorem liftOldCycle_vertices (Q : GraphCycle G) (hE : Q.edgeSet ⊆ P.selected) (hV) :
    (P.liftOldCycle Q hE hV).vertexSet = P.oldVertex '' {v | v.val ∈ Q.vertexSet} := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨Q.vertex i,hV _ ⟨i,rfl⟩⟩,⟨i,rfl⟩,rfl⟩
  · rintro ⟨v,⟨i,hi⟩,rfl⟩
    exact ⟨i, congrArg P.oldVertex (Subtype.ext hi)⟩

theorem liftOldCycle_edges (Q : GraphCycle G) (hE : Q.edgeSet ⊆ P.selected) (hV) :
    (P.liftOldCycle Q hE hV).edgeSet = P.oldEdge '' {e | e.val ∈ Q.edgeSet} := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨Q.edge i,hE ⟨i,rfl⟩⟩,⟨i,rfl⟩,rfl⟩
  · rintro ⟨v,⟨i,hi⟩,rfl⟩
    exact ⟨i, congrArg P.oldEdge (Subtype.ext hi)⟩

theorem liftOldCycle_image (Q : GraphCycle G) (hE : Q.edgeSet ⊆ P.selected) (hV) :
    (P.drawing A).cycleImage (P.liftOldCycle Q hE hV) = D.drawing.cycleImage Q := by
  unfold LocalDrawing.cycleImage LocalDrawing.graphImage
  rw [P.liftOldCycle_vertices,P.liftOldCycle_edges]
  ext x
  constructor
  · rintro (⟨v,⟨w,hw,rfl⟩,hwx⟩|hx)
    · exact Or.inl ⟨w.val,hw,by simpa only [show (P.drawing A).vertexPoint = P.point A from rfl,P.point_old] using hwx⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hx
      obtain ⟨hel,hxe⟩ := mem_iUnion.mp he
      obtain ⟨f,hf,rfl⟩ := hel
      rw [P.drawing_edgeImage_old A f] at hxe
      exact Or.inr (mem_iUnion.mpr ⟨f.val,mem_iUnion.mpr ⟨hf,hxe⟩⟩)
  · rintro (⟨v,hv,rfl⟩|hx)
    · exact Or.inl ⟨P.oldVertex ⟨v,hV v hv⟩,⟨⟨v,hV v hv⟩,hv,rfl⟩,P.point_old A _⟩
    · obtain ⟨f,hf⟩ := mem_iUnion.mp hx
      obtain ⟨hfe,hxf⟩ := mem_iUnion.mp hf
      let e : P.selected := ⟨f,hE hfe⟩
      refine Or.inr (mem_iUnion.mpr ⟨P.oldEdge e,mem_iUnion.mpr ⟨⟨e,hfe,rfl⟩,?_⟩⟩)
      rw [P.drawing_edgeImage_old A e]
      exact hxf


/-- The actual nested circles retain their exact disks and boundary images
after old edges have been relabeled in the globally drawn auxiliary graph. -/
noncomputable def liftNestedCycles
    {r : ℕ} (C : NestedJordanCycles D r) (hC : nestedCircleEdges C ⊆ P.selected)
    (B : LocalDiskEmbedding P.graph) (hB : B.drawing = P.drawing A)
    (hD : D.disk.closedDisk ⊆ B.disk.openDisk) : NestedJordanCycles B r where
  circle i := {
    cycle := P.liftOldCycle (C.circle i).cycle
      (fun _ he => hC (mem_iUnion.mpr ⟨i,he⟩))
      (fun v hv => C.disks_in_disk i (by
        have hh : D.drawing.vertexPoint v ∈ D.drawing.cycleImage (C.circle i).cycle :=
          Or.inl ⟨v,hv,rfl⟩
        rw [(C.circle i).image_eq_boundary,(C.circle i).disk.boundary_eq_closed_sdiff_open] at hh
        exact hh.1))
    disk := (C.circle i).disk
    edges_local := by rw [hB]; exact fun e _ => P.drawing_all_edges A e
    image_eq_boundary := by
      rw [hB,P.liftOldCycle_image A]
      exact (C.circle i).image_eq_boundary
  }
  disks_in_disk i := (C.disks_in_disk i).trans (hD.trans (by
    rw [← B.disk.closure_openDisk]
    exact subset_closure))
  nesting := C.nesting
  vertices_disjoint := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    rw [P.liftOldCycle_vertices] at hx hy
    obtain ⟨v,hv,rfl⟩ := hx
    obtain ⟨w,hw,he⟩ := hy
    have hh := P.oldVertex_injective he
    subst w
    exact disjoint_left.mp (C.vertices_disjoint i j hij) hv hw

#print axioms liftNestedCycles
end PendantGraphInput
end Q23.Repair
