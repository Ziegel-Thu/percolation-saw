import RepairDryWellPreparationPendantSeams
import RepairDrawingPathInclusion

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

private theorem point_mem_cycle_iff (d : LocalDrawing G) (S : GraphCycle G) (v : G.Vertex) :
    d.vertexPoint v ∈ d.cycleImage S ↔ v ∈ S.vertexSet := by
  constructor
  · rintro (⟨u,hu,huv⟩|h)
    · exact d.vertex_injective huv ▸ hu
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨hes,he⟩ := mem_iUnion.mp he
      obtain ⟨hel,t,ht⟩ := mem_iUnion.mp he
      have hv : G.src e = v ∨ G.dst e = v := by
        by_cases h0 : t = intervalZero
        · subst t
          exact Or.inl (d.vertex_injective ((d.arc_start e hel).symm.trans ht))
        · by_cases h1 : t = intervalOne
          · subst t
            exact Or.inr (d.vertex_injective ((d.arc_end e hel).symm.trans ht))
          · exact (d.arc_avoids_vertices e hel t h0 h1 v ht).elim
      obtain ⟨i,rfl⟩ := hes
      rcases S.incidence i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hv with hv|hv
      · exact ⟨_,h₁.symm.trans hv⟩
      · exact ⟨_,h₂.symm.trans hv⟩
      · exact ⟨_,h₁.symm.trans hv⟩
      · exact ⟨_,h₂.symm.trans hv⟩
  · intro hv
    exact Or.inl ⟨v,hv,rfl⟩

/-- All and only the closed-disc vertices of the original cycle occur in
its actual maximal branch linkage. -/
theorem ActualConvexInputs.branch_cover_iff (Y : ActualConvexInputs C S) (v : G.Vertex) :
    (∃ i, v ∈ (Y.branches.path i).vertexSet) ↔
      v ∈ S.vertexSet ∧ D.drawing.vertexPoint v ∈ D.disk.closedDisk := by
  constructor
  · rintro ⟨i,hi⟩
    have hh : D.drawing.vertexPoint v ∈ Y.branches.image D.drawing :=
      mem_iUnion.mpr ⟨i,(D.drawing.vertex_mem_pathImage_iff _ _).mpr hi⟩
    rw [Y.branches_image] at hh
    exact ⟨(point_mem_cycle_iff _ _ _).mp hh.1,hh.2⟩
  · rintro ⟨hv,hc⟩
    have hh : D.drawing.vertexPoint v ∈ Y.branches.image D.drawing := Y.branches_image.symm ▸
      ⟨(point_mem_cycle_iff _ _ _).mpr hv,hc⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact ⟨i,(D.drawing.vertex_mem_pathImage_iff _ _).mp hi⟩

abbrev OutsideCycleVertex (D : LocalDiskEmbedding G) (S : GraphCycle G) :=
  {v : G.Vertex // v ∈ S.vertexSet ∧ D.drawing.vertexPoint v ∉ D.disk.closedDisk}

private instance outsideFinite (D : LocalDiskEmbedding G) (S : GraphCycle G) :
    Finite (OutsideCycleVertex D S) :=
  Finite.of_injective (fun v : OutsideCycleVertex D S => (v.val : Fin G.vertexCount)) Subtype.val_injective

noncomputable abbrev ActualConvexInputs.spliceLabel (Y : ActualConvexInputs C S) :=
  (Fintype.ofFinite (Fin Y.branches.count ⊕ OutsideCycleVertex D S))

noncomputable def ActualConvexInputs.spliceCode (Y : ActualConvexInputs C S) :
    Fin (Y.spliceLabel.card) ≃ Fin Y.branches.count ⊕ OutsideCycleVertex D S :=
  (@Fintype.equivFin _ Y.spliceLabel).symm

private def outsidePointPath (v : G.Vertex) : GraphPath G where
  length := 0
  vertex := fun _ => v
  edge := Fin.elim0
  vertex_injective := by
    intro i j _
    exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  incidence := by
    intro i
    exact i.elim0

private theorem outsidePointPath_vertices (v : G.Vertex) :
    (outsidePointPath v).vertexSet = {v} := by
  ext w
  change (∃ _ : Fin 1, v = w) ↔ w ∈ ({v} : Set G.Vertex)
  exact ⟨fun ⟨_,h⟩ => mem_singleton_iff.mpr h.symm,fun h => ⟨0,(mem_singleton_iff.mp h).symm⟩⟩

/-- Piece family obtained by retaining original singletons outside the
closed disk and using either the original or replacement paths inside. -/
noncomputable def ActualConvexInputs.splicePieces (Y : ActualConvexInputs C S)
    (Q : Fin Y.branches.count → GraphPath G) (i : Fin Y.spliceLabel.card) : GraphPath G :=
  (Y.spliceCode i).elim Q (fun v => outsidePointPath v.val)

theorem ActualConvexInputs.splicePieces_disjoint (Y : ActualConvexInputs C S)
    (Q : Fin Y.branches.count → GraphPath G)
    (hQ : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet)
    (hQc : ∀ i v, v ∈ (Q i).vertexSet → D.drawing.vertexPoint v ∈ D.disk.closedDisk)
    (i j : Fin Y.spliceLabel.card) (hij : i ≠ j) :
    Disjoint (Y.splicePieces Q i).vertexSet (Y.splicePieces Q j).vertexSet := by
  have hcd : Y.spliceCode i ≠ Y.spliceCode j := Y.spliceCode.injective.ne hij
  unfold splicePieces
  cases hi : Y.spliceCode i <;> cases hj : Y.spliceCode j <;>
    simp only [hi,hj] at hcd <;> simp only [Sum.elim_inl,Sum.elim_inr]
  · exact hQ _ _ (fun h => hcd (congrArg Sum.inl h))
  · rw [outsidePointPath_vertices]
    apply disjoint_left.mpr
    intro v hv hv'
    obtain rfl := mem_singleton_iff.mp hv'
    exact (‹OutsideCycleVertex D S›.property.2)
      (hQc _ _ hv)
  · rw [outsidePointPath_vertices]
    apply disjoint_left.mpr
    intro v hv hv'
    obtain rfl := mem_singleton_iff.mp hv
    exact (‹OutsideCycleVertex D S›.property.2)
      (hQc _ _ hv')
  · rw [outsidePointPath_vertices,outsidePointPath_vertices]
    apply disjoint_left.mpr
    intro v hv hv'
    exact hcd (congrArg Sum.inr (Subtype.ext
      ((mem_singleton_iff.mp hv).symm.trans (mem_singleton_iff.mp hv'))))

/-- The old paths together with old exterior singletons are the complete
maximal selected-edge partition of the original cycle. -/
noncomputable def ActualConvexInputs.oldPartition (Y : ActualConvexInputs C S) :
    ClosedEdgeBranchPartition D.drawing.localEdges S where
  count := Y.spliceLabel.card
  branch := Y.splicePieces Y.branches.path
  vertices_on_cycle := by
    intro i v hv
    unfold splicePieces at hv
    cases hc : Y.spliceCode i with
    | inl j =>
      rw [hc] at hv
      exact ((Y.branch_cover_iff v).mp ⟨j,hv⟩).1
    | inr w =>
      rw [hc] at hv
      change v ∈ (outsidePointPath w.val).vertexSet at hv
      rw [outsidePointPath_vertices,mem_singleton_iff] at hv
      exact hv.symm ▸ w.property.1
  edges_on_cycle := by
    intro i e he
    unfold splicePieces at he
    cases hc : Y.spliceCode i with
    | inl j =>
      rw [hc] at he
      exact Y.branch_on_cycle j he
    | inr w =>
      rw [hc] at he
      simp only [Sum.elim_inr] at he
      obtain ⟨i,_⟩ := he
      exact Fin.elim0 i
  vertex_disjoint := Y.splicePieces_disjoint _ Y.branches.disjoint_vertices
    (fun i v hv => Y.branch_closed i ((D.drawing.vertex_mem_pathImage_iff _ _).mpr hv))
  cover_vertices := by
    intro v hv
    by_cases h : D.drawing.vertexPoint v ∈ D.disk.closedDisk
    · obtain ⟨j,hj⟩ := (Y.branch_cover_iff v).mpr ⟨hv,h⟩
      refine ⟨Y.spliceCode.symm (Sum.inl j),?_⟩
      unfold splicePieces
      rw [Y.spliceCode.apply_symm_apply]
      exact hj
    · let w : OutsideCycleVertex D S := ⟨v,hv,h⟩
      refine ⟨Y.spliceCode.symm (Sum.inr w),?_⟩
      unfold splicePieces
      rw [Y.spliceCode.apply_symm_apply]
      change v ∈ (outsidePointPath v).vertexSet
      exact ⟨0,rfl⟩
  cover_edges := by
    intro e he
    obtain ⟨j,hj⟩ := Y.branch_edge_cover e he
    refine ⟨Y.spliceCode.symm (Sum.inl j),?_⟩
    unfold splicePieces
    rw [Y.spliceCode.apply_symm_apply]
    exact hj

#print axioms ActualConvexInputs.oldPartition
end PendantGraphInput
end Q23.Repair
