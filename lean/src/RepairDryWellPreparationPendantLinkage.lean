import RepairDryWellPreparationPendantPaths

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {I : Type} [Finite I]
variable (P : PendantGraphInput D I)
variable (A : D.disk.PendantArcs (fun v : BoundaryVertices D => D.drawing.vertexPoint v.val))

private theorem pendant_edgeImage_eq_range (e : P.graph.Edge) :
    (P.drawing A).edgeImage e = range (P.arc A e) := by
  ext x
  constructor
  · intro hx
    exact (mem_iUnion.mp hx).2
  · intro hx
    exact mem_iUnion.mpr ⟨P.drawing_all_edges A e,hx⟩

theorem drawing_edgeImage_old (e : P.selected) :
    (P.drawing A).edgeImage (P.oldEdge e) = D.drawing.edgeImage e.val := by
  rw [pendant_edgeImage_eq_range,P.arc_old]
  ext x
  constructor
  · intro hx
    exact mem_iUnion.mpr ⟨P.selected_local e.property,hx⟩
  · intro hx
    exact (mem_iUnion.mp hx).2

theorem liftOldPath_image (Q : GraphPath G) (hE : Q.edgeSet ⊆ P.selected) (hV) :
    (P.drawing A).pathImage (P.liftOldPath Q hE hV) = D.drawing.pathImage Q := by
  unfold LocalDrawing.pathImage LocalDrawing.graphImage
  rw [P.liftOldPath_vertices,P.liftOldPath_edges]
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

theorem extendedPath_clip_eq (Q : GraphPath G) (hE : Q.edgeSet ⊆ P.selected) (hV)
    (hQ : D.drawing.pathImage Q ⊆ D.disk.closedDisk)
    (i j : I) (hi : P.base i = Q.start) (hj : P.base j = Q.finish)
    (R : GraphPath P.graph)
    (hrV : R.vertexSet = (P.liftOldPath Q hE hV).vertexSet ∪ {P.leafVertex i,P.leafVertex j})
    (hrE : R.edgeSet = (P.liftOldPath Q hE hV).edgeSet ∪ {P.leafEdge i,P.leafEdge j}) :
    (P.drawing A).pathImage R ∩ D.disk.closedDisk = D.drawing.pathImage Q := by
  have hImage := P.liftOldPath_image A Q hE hV
  apply Subset.antisymm
  · rintro z ⟨hz,hzc⟩
    rcases hz with ⟨x,hx,rfl⟩|hz
    · rw [hrV] at hx
      rcases hx with h|h
      · rw [← hImage]
        exact Or.inl ⟨x,h,rfl⟩
      · rcases (show x = P.leafVertex i ∨ x = P.leafVertex j by simpa using h) with rfl|rfl
        · exact (P.drawing_leaf_outside A i hzc).elim
        · exact (P.drawing_leaf_outside A j hzc).elim
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨hel,hze⟩ := mem_iUnion.mp he
      rw [hrE] at hel
      rcases hel with h|h
      · rw [← hImage]
        exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨h,hze⟩⟩)
      · have hleaf (k : I) (hk : P.base k ∈ Q.vertexSet)
            (hz : z ∈ (P.drawing A).edgeImage (P.leafEdge k)) : z ∈ D.drawing.pathImage Q := by
          rw [pendant_edgeImage_eq_range,P.arc_leaf] at hz
          obtain ⟨t,rfl⟩ := hz
          have ht : t = intervalZero := by
            by_contra ht
            exact A.outside _ _ _ ht hzc
          subst t
          exact Or.inl ⟨P.base k,hk,(A.starts (P.anchor k) (P.side k)).symm⟩
        rcases (show e = P.leafEdge i ∨ e = P.leafEdge j by simpa using h) with rfl|rfl
        · exact hleaf i (hi ▸ ⟨0,rfl⟩) hze
        · exact hleaf j (hj ▸ ⟨Fin.last _,rfl⟩) hze
  · intro z hz
    refine ⟨?_,hQ hz⟩
    rw [← hImage] at hz
    rcases hz with ⟨v,hv,rfl⟩|hz
    · exact Or.inl ⟨v,hrV ▸ Or.inl hv,rfl⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨hEP,hze⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hrE ▸ Or.inl hEP,hze⟩⟩)

variable {r : ℕ}

/-- The exact auxiliary linkage, genuinely vertex-disjoint across branches,
with each pendant path clipping back to exactly its old physical branch. -/
theorem exists_actual_pendantLinkage
    (C : NestedJordanCycles D r) (L : PathLinkage G)
    (hE : ∀ j, (L.path j).edgeSet ⊆ D.drawing.localEdges)
    (hends : ∀ j, D.drawing.vertexPoint (L.path j).start ∈ D.disk.boundary ∧
      D.drawing.vertexPoint (L.path j).finish ∈ D.disk.boundary)
    (hclosed : ∀ j, D.drawing.pathImage (L.path j) ⊆ D.disk.closedDisk)
    (A : D.disk.PendantArcs (fun v : BoundaryVertices D => D.drawing.vertexPoint v.val)) :
    let P := ofClosedBranches C L hE hends
    ∃ K : PathLinkage P.graph, ∃ eq : Fin L.count ≃ Fin K.count, ∀ j,
      (K.path (eq j)).start = P.leafVertex (j,false) ∧
      (K.path (eq j)).finish = P.leafVertex (j,true) ∧
      (P.drawing A).pathImage (K.path (eq j)) ∩ D.disk.closedDisk =
        D.drawing.pathImage (L.path j) := by
  classical
  let P := ofClosedBranches C L hE hends
  have hES (j : Fin L.count) : (L.path j).edgeSet ⊆ P.selected := fun _ he =>
    Or.inr (mem_iUnion.mpr ⟨j,he⟩)
  have hVS (j : Fin L.count) (v : G.Vertex) (hv : v ∈ (L.path j).vertexSet) :
      D.drawing.vertexPoint v ∈ D.disk.closedDisk := hclosed j (Or.inl ⟨v,hv,rfl⟩)
  have ext (j : Fin L.count) := P.exists_extendOldPath (L.path j) (hES j) (hVS j)
    (j,false) (j,true) (by simp) rfl rfl
  choose R hR0 hR1 hRV hRE using ext
  let K : PathLinkage P.graph := ⟨L.count,R,by
    intro i j hij
    rw [hRV,hRV,P.liftOldPath_vertices,P.liftOldPath_vertices]
    apply disjoint_left.mpr
    intro x hx hy
    rcases hx with ⟨v,hv,rfl⟩|hx <;> rcases hy with ⟨w,hw,hwx⟩|hy
    · have hh := P.oldVertex_injective hwx
      subst w
      exact disjoint_left.mp (L.disjoint_vertices i j hij) hv hw
    · rcases (show P.oldVertex v = P.leafVertex (j,false) ∨
          P.oldVertex v = P.leafVertex (j,true) by simpa using hy) with h|h
      · exact P.old_ne_leaf _ _ h
      · exact P.old_ne_leaf _ _ h
    · rcases (show x = P.leafVertex (i,false) ∨ x = P.leafVertex (i,true) by simpa using hx) with rfl|rfl
      · exact P.old_ne_leaf _ _ hwx
      · exact P.old_ne_leaf _ _ hwx
    · have hxi : x = P.leafVertex (i,false) ∨ x = P.leafVertex (i,true) := by simpa using hx
      have hyj : x = P.leafVertex (j,false) ∨ x = P.leafVertex (j,true) := by simpa using hy
      rcases hxi with hi|hi <;> rcases hyj with hj|hj <;>
        exact hij (congrArg Prod.fst (P.leafVertex_injective (hi.symm.trans hj)))⟩
  refine ⟨K,Equiv.refl _,?_⟩
  intro j
  exact ⟨hR0 j,hR1 j,P.extendedPath_clip_eq A (L.path j) (hES j) (hVS j) (hclosed j)
    (j,false) (j,true) rfl rfl (R j) (hRV j) (hRE j)⟩

#print axioms exists_actual_pendantLinkage
end PendantGraphInput
end Q23.Repair
