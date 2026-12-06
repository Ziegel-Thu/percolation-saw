import RepairDryWellPreparationPendantCycles

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {I : Type} [Finite I]
variable (P : PendantGraphInput D I)
variable (A : D.disk.PendantArcs (fun v : BoundaryVertices D => D.drawing.vertexPoint v.val))

theorem oldVertex_of_point_mem (v : P.graph.Vertex)
    (hv : (P.drawing A).vertexPoint v ∈ D.disk.closedDisk) :
    ∃ w, P.oldVertex w = v := by
  let E : InteriorVertices D ⊕ I ≃ Fin P.graph.vertexCount := vertexCode
  cases h : E.symm v with
  | inl w => exact ⟨w,(congrArg E h).symm.trans (E.apply_symm_apply v)⟩
  | inr i =>
    have hv' : P.leafVertex i = v := (congrArg E h).symm.trans (E.apply_symm_apply v)
    exact ((P.drawing_leaf_outside A i) (hv'.symm ▸ hv)).elim

theorem oldEdge_of_image_subset (e : P.graph.Edge)
    (he : (P.drawing A).edgeImage e ⊆ D.disk.closedDisk) :
    ∃ f, P.oldEdge f = e := by
  cases h : P.edgeCode.symm e with
  | inl f => exact ⟨f,(congrArg P.edgeCode h).symm.trans (P.edgeCode.apply_symm_apply e)⟩
  | inr i =>
    have hf : P.leafEdge i = e :=
      (congrArg P.edgeCode h).symm.trans (P.edgeCode.apply_symm_apply e)
    subst e
    have hl := P.drawing_all_edges A (P.leafEdge i)
    have hz : (P.drawing A).vertexPoint (P.leafVertex i) ∈ (P.drawing A).edgeImage (P.leafEdge i) :=
      mem_iUnion.mpr ⟨hl,intervalOne,
        ((P.drawing A).arc_end _ hl).trans (congrArg (P.drawing A).vertexPoint (P.dst_leaf i))⟩
    exact (P.drawing_leaf_outside A i (he hz)).elim

private theorem reflect_old_incidence (e : P.selected) (v w : InteriorVertices D)
    (h : P.graph.Incident (P.oldEdge e) (P.oldVertex v) (P.oldVertex w)) :
    G.Incident e.val v.val w.val := by
  unfold FiniteMultigraph.Incident at h ⊢
  rw [P.src_old,P.dst_old] at h
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨congrArg Subtype.val (P.oldVertex_injective h₁),
      congrArg Subtype.val (P.oldVertex_injective h₂)⟩
  · exact Or.inr ⟨congrArg Subtype.val (P.oldVertex_injective h₁),
      congrArg Subtype.val (P.oldVertex_injective h₂)⟩

/-- A completely closed-disc auxiliary path consists solely of retained old
edges and vertices, and can be pulled back to the exact old physical path. -/
theorem exists_projectOldPath (R : GraphPath P.graph)
    (hr : (P.drawing A).pathImage R ⊆ D.disk.closedDisk) :
    ∃ (Q : GraphPath G) (hE : Q.edgeSet ⊆ P.selected)
      (hV : ∀ v ∈ Q.vertexSet, D.drawing.vertexPoint v ∈ D.disk.closedDisk),
      Q.length = R.length ∧
      (P.liftOldPath Q hE hV).start = R.start ∧
      (P.liftOldPath Q hE hV).finish = R.finish ∧
      (P.liftOldPath Q hE hV).vertexSet = R.vertexSet ∧
      (P.liftOldPath Q hE hV).edgeSet = R.edgeSet ∧
      D.drawing.pathImage Q = (P.drawing A).pathImage R := by
  classical
  have hvs (i : Fin (R.length+1)) : ∃ v, P.oldVertex v = R.vertex i :=
    P.oldVertex_of_point_mem A _ (hr (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩))
  have hes (i : Fin R.length) : ∃ e, P.oldEdge e = R.edge i :=
    P.oldEdge_of_image_subset A _ fun z hz =>
      hr (Or.inr (mem_iUnion.mpr ⟨R.edge i,mem_iUnion.mpr ⟨⟨i,rfl⟩,hz⟩⟩))
  choose V hV using hvs
  choose E hE using hes
  let Q : GraphPath G := {
    length := R.length
    vertex := fun i => (V i).val
    edge := fun i => (E i).val
    vertex_injective := by
      intro i j h
      apply R.vertex_injective
      rw [← hV i,← hV j]
      exact congrArg P.oldVertex (Subtype.ext h)
    incidence := by
      intro i
      apply P.reflect_old_incidence
      rw [hE i,hV i.castSucc,hV i.succ]
      exact R.incidence i }
  have hQv : ∀ v ∈ Q.vertexSet, D.drawing.vertexPoint v ∈ D.disk.closedDisk := by
    intro v hv
    obtain ⟨i,rfl⟩ := hv
    exact (V i).property
  have hQe : Q.edgeSet ⊆ P.selected := by
    rintro _ ⟨i,rfl⟩
    exact (E i).property
  let H := P.liftOldPath Q hQe hQv
  have hv (i : Fin (R.length+1)) : H.vertex i = R.vertex i := hV i
  have he (i : Fin R.length) : H.edge i = R.edge i := hE i
  have hvset : H.vertexSet = R.vertexSet := by
    unfold GraphPath.vertexSet
    congr 1
    exact funext hv
  have heset : H.edgeSet = R.edgeSet := by
    unfold GraphPath.edgeSet
    congr 1
    exact funext he
  refine ⟨Q,hQe,hQv,rfl,hv 0,hv (Fin.last _),hvset,heset,?_⟩
  rw [← P.liftOldPath_image A Q hQe hQv]
  unfold LocalDrawing.pathImage
  rw [hvset,heset]

/-- A completely closed-disc auxiliary cycle consists solely of retained old
edges and vertices, and can be pulled back to the exact old physical cycle. -/
theorem exists_projectOldCycle (R : GraphCycle P.graph)
    (hr : (P.drawing A).cycleImage R ⊆ D.disk.closedDisk) :
    ∃ (Q : GraphCycle G) (hE : Q.edgeSet ⊆ P.selected)
      (hV : ∀ v ∈ Q.vertexSet, D.drawing.vertexPoint v ∈ D.disk.closedDisk),
      Q.length = R.length ∧
      (P.liftOldCycle Q hE hV).vertexSet = R.vertexSet ∧
      (P.liftOldCycle Q hE hV).edgeSet = R.edgeSet ∧
      D.drawing.cycleImage Q = (P.drawing A).cycleImage R := by
  classical
  have hvs (i : Fin (R.length)) : ∃ v, P.oldVertex v = R.vertex i :=
    P.oldVertex_of_point_mem A _ (hr (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩))
  have hes (i : Fin R.length) : ∃ e, P.oldEdge e = R.edge i :=
    P.oldEdge_of_image_subset A _ fun z hz =>
      hr (Or.inr (mem_iUnion.mpr ⟨R.edge i,mem_iUnion.mpr ⟨⟨i,rfl⟩,hz⟩⟩))
  choose V hV using hvs
  choose E hE using hes
  let Q : GraphCycle G := {
    length := R.length
    length_ge_two := R.length_ge_two
    vertex := fun i => (V i).val
    edge := fun i => (E i).val
    vertex_injective := by
      intro i j h
      apply R.vertex_injective
      rw [← hV i,← hV j]
      exact congrArg P.oldVertex (Subtype.ext h)
    edge_injective := by
      intro i j h
      apply R.edge_injective
      rw [← hE i,← hE j]
      exact congrArg P.oldEdge (Subtype.ext h)
    incidence := by
      intro i
      apply P.reflect_old_incidence
      rw [hE i,hV i,hV (cycleNext R.length (by have := R.length_ge_two; omega) i)]
      exact R.incidence i }
  have hQv : ∀ v ∈ Q.vertexSet, D.drawing.vertexPoint v ∈ D.disk.closedDisk := by
    intro v hv
    obtain ⟨i,rfl⟩ := hv
    exact (V i).property
  have hQe : Q.edgeSet ⊆ P.selected := by
    rintro _ ⟨i,rfl⟩
    exact (E i).property
  let H := P.liftOldCycle Q hQe hQv
  have hv (i : Fin (R.length)) : H.vertex i = R.vertex i := hV i
  have he (i : Fin R.length) : H.edge i = R.edge i := hE i
  have hvset : H.vertexSet = R.vertexSet := by
    unfold GraphCycle.vertexSet
    congr 1
    exact funext hv
  have heset : H.edgeSet = R.edgeSet := by
    unfold GraphCycle.edgeSet
    congr 1
    exact funext he
  refine ⟨Q,hQe,hQv,rfl,hvset,heset,?_⟩
  rw [← P.liftOldCycle_image A Q hQe hQv]
  unfold LocalDrawing.cycleImage
  rw [hvset,heset]

#print axioms exists_projectOldPath
#print axioms exists_projectOldCycle
end PendantGraphInput
end Q23.Repair
