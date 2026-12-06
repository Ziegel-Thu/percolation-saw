import RepairCombingCutAnnularNormalizationSingleRow

open Set
namespace Q23.Repair
namespace AnnularContactFiber

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

private theorem branchPartition_path_subset {C : GraphCycle G} {Z : Set G.Edge}
    (K : ClosedEdgeBranchPartition Z C) (P : GraphPath G)
    (hP : P.edgeSet ⊆ C.edgeSet ∩ Z) (i : Fin K.count)
    {u : G.Vertex} (hu : u ∈ P.vertexSet) (hi : u ∈ (K.branch i).vertexSet) :
    P.vertexSet ⊆ (K.branch i).vertexSet := by
  have hStep (j : Fin P.length) :
      P.vertex j.castSucc ∈ (K.branch i).vertexSet ↔
        P.vertex j.succ ∈ (K.branch i).vertexSet := by
    obtain ⟨k,hk⟩ := K.cover_edges _ (hP ⟨j,rfl⟩)
    have hends : G.src (P.edge j) ∈ (K.branch k).vertexSet ∧
        G.dst (P.edge j) ∈ (K.branch k).vertexSet := by
      obtain ⟨l,hl⟩ := hk
      rw [← hl]
      rcases (K.branch k).incidence l with h|h <;> exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
    have hboth : P.vertex j.castSucc ∈ (K.branch k).vertexSet ∧
        P.vertex j.succ ∈ (K.branch k).vertexSet := by
      rcases P.incidence j with h|h
      · exact ⟨h.1 ▸ hends.1,h.2 ▸ hends.2⟩
      · exact ⟨h.2 ▸ hends.2,h.1 ▸ hends.1⟩
    constructor
    · intro h
      exact (K.annular_branch_eq hboth.1 h) ▸ hboth.2
    · intro h
      exact (K.annular_branch_eq hboth.2 h) ▸ hboth.1
  have hh (j : Fin (P.length+1)) :
      P.start ∈ (K.branch i).vertexSet ↔ P.vertex j ∈ (K.branch i).vertexSet := by
    induction j using Fin.induction with
    | zero => exact Iff.rfl
    | succ j ih => exact ih.trans (hStep j)
  obtain ⟨j,rfl⟩ := hu
  rintro _ ⟨k,rfl⟩
  exact (hh k).mp ((hh j).mpr hi)

private theorem row_branchAt_injective (hspan : S.vertexSet = univ) (j : Fin a)
    (K : ClosedEdgeBranchPartition S.edgeSet (R.circle j).cycle) :
    Function.Injective (fun i : Fin K.count => B.annularBranchAt (K.branch i).start
      (hspan.symm ▸ mem_univ _)) := by
  intro i k he
  let x := B.annularBranchAt (K.branch i).start (hspan.symm ▸ mem_univ _)
  have h₁ : (K.branch i).start ∈ (B.branch x).vertexSet := B.annularBranchAt_mem _ _
  have he' : B.annularBranchAt (K.branch k).start (hspan.symm ▸ mem_univ _) = x := he.symm
  have h₂ : (K.branch k).start ∈ (B.branch x).vertexSet := by
    rw [← he']
    exact B.annularBranchAt_mem (K.branch k).start (hspan.symm ▸ mem_univ _)
  by_cases hpos : 0 < (B.branch x).length
  · obtain ⟨l,_,hl,he⟩ := annular_work_branch_circle R B x hpos
    have hlj : l = j := by
      by_contra hn
      exact disjoint_left.mp (R.circle_vertices_disjoint l j hn) (hl h₁)
        (K.vertices_on_cycle i ⟨0,rfl⟩)
    have hP : (B.branch x).edgeSet ⊆ (R.circle j).cycle.edgeSet ∩ S.edgeSet :=
      fun e h => ⟨hlj ▸ he h,(B.edges_on_cycle x h).1⟩
    exact K.annular_branch_eq (branchPartition_path_subset K _ hP i h₁ ⟨0,rfl⟩ h₂) ⟨0,rfl⟩
  · obtain ⟨u,hu⟩ := h₁
    obtain ⟨v,hv⟩ := h₂
    have huv : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
    have hh : (K.branch i).start = (K.branch k).start := hu.symm.trans (huv ▸ hv)
    have hmem : (K.branch k).start ∈ (K.branch i).vertexSet := by rw [← hh]; exact ⟨0,rfl⟩
    exact K.annular_branch_eq hmem ⟨0,rfl⟩

include X in
private theorem row_branchAt_const (hspan : S.vertexSet = univ) (j : Fin a)
    (hj : 0 < j.val ∧ j.val+1 < a)
    (K : ClosedEdgeBranchPartition S.edgeSet (R.circle j).cycle)
    (i : Fin K.count) {v : G.Vertex} (hv : v ∈ (K.branch i).vertexSet) :
    B.annularBranchAt v (hspan.symm ▸ mem_univ _) =
      B.annularBranchAt (K.branch i).start (hspan.symm ▸ mem_univ _) := by
  apply X.point_injective
  have hP : (K.branch i).edgeSet ⊆ S.edgeSet ∩ annularWorkZeroEdges R := fun e he =>
    ⟨(K.edges_on_cycle i he).2,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,(K.edges_on_cycle i he).1⟩⟩⟩
  have hh := X.path_vertices_map_const _ hP v hv
  exact (X.image_branch_eq_point _ ((A.drawing.vertex_mem_pathImage_iff _ _).mpr
      (B.annularBranchAt_mem v (hspan.symm ▸ mem_univ _)))).symm.trans
    (hh.trans (X.image_branch_eq_point _ ((A.drawing.vertex_mem_pathImage_iff _ _).mpr
      (B.annularBranchAt_mem (K.branch i).start (hspan.symm ▸ mem_univ _)))))

/-- At least two retained old edges give an actual ordinary graph cycle.
No edge identity or point of the old boundary image is replaced. -/
theorem multiple_residual_row (hspan : S.vertexSet = univ) (j : Fin a)
    (hj : 0 < j.val ∧ j.val+1 < a)
    (hm : ∃ e ∈ (R.circle j).cycle.edgeSet \ S.edgeSet,
      ∃ f ∈ (R.circle j).cycle.edgeSet \ S.edgeSet, e ≠ f) :
    ∃ J : EmbeddedJordanCycle (X.drawing hspan),
      J.cycle.edgeSet = (R.circle j).cycle.edgeSet \ S.edgeSet ∧
      J.disk.boundary = X.map '' (R.circle j).disk.boundary ∧
      J.disk.openDisk = X.map '' (R.circle j).disk.openDisk ∧
      J.disk.closedDisk = X.map '' (R.circle j).disk.closedDisk := by
  let C := R.circle j
  obtain ⟨K⟩ : Nonempty (ClosedEdgeBranchPartition S.edgeSet C.cycle) := by
    obtain ⟨e,he,_,_,_⟩ := hm
    obtain ⟨i,hie⟩ := he.1
    exact closedEdgeBranchPartition_of_omittedEdge _ _ i (hie.symm ▸ he.2)
  obtain ⟨O⟩ := PendantGraphInput.exists_spliceOrder K hm
  let V (i : Fin K.count) := B.annularBranchAt (K.branch (O.order i)).start (hspan.symm ▸ mem_univ _)
  have hstart (i : Fin K.count) : O.start i ∈ (K.branch (O.order i)).vertexSet := by
    rcases O.orient i with ⟨h,_⟩|⟨h,_⟩
    · exact ⟨0,h⟩
    · exact ⟨Fin.last _,h⟩
  have hfinish (i : Fin K.count) : O.finish i ∈ (K.branch (O.order i)).vertexSet := by
    rcases O.orient i with ⟨_,h⟩|⟨_,h⟩
    · exact ⟨Fin.last _,h⟩
    · exact ⟨0,h⟩
  have hsrc (e : G.Edge) (i : Fin K.count) (h : G.src e ∈ (K.branch (O.order i)).vertexSet) :
      (B.annularQuotient hspan).src e = V i :=
    X.row_branchAt_const hspan j hj K _ h
  have hdst (e : G.Edge) (i : Fin K.count) (h : G.dst e ∈ (K.branch (O.order i)).vertexSet) :
      (B.annularQuotient hspan).dst e = V i :=
    X.row_branchAt_const hspan j hj K _ h
  let Q : GraphCycle (B.annularQuotient hspan) :=
    { length := K.count
      length_ge_two := O.geTwo
      vertex := V
      edge := O.seam
      vertex_injective := (row_branchAt_injective hspan j K).comp O.order.injective
      edge_injective := O.seam_injective
      incidence := fun i => by
        rcases O.seam_incident i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
        · exact Or.inl ⟨hsrc _ _ (h₁.symm ▸ hfinish i),hdst _ _ (h₂.symm ▸ hstart _)⟩
        · exact Or.inr ⟨hsrc _ _ (h₁.symm ▸ hstart _),hdst _ _ (h₂.symm ▸ hfinish i)⟩ }
  have hE : Q.edgeSet = C.cycle.edgeSet \ S.edgeSet := O.exact_seams
  have hloc : Q.edgeSet ⊆ (X.drawing hspan).localEdges := by
    intro e he
    have he' := hE ▸ he
    exact ⟨C.edges_local he'.1,fun h => he'.2 h.1⟩
  obtain ⟨J,hJ⟩ := (X.drawing hspan).exists_cycleJordanDisk Q hloc
  have hvmem (v : G.Vertex) (hv : v ∈ C.cycle.vertexSet) :
      X.map (A.drawing.vertexPoint v) ∈ (X.drawing hspan).vertexPoint '' Q.vertexSet := by
    obtain ⟨i,hi⟩ := K.cover_vertices v hv
    obtain ⟨k,hk⟩ := O.order.surjective i
    refine ⟨V k,⟨k,rfl⟩,?_⟩
    have he := X.row_branchAt_const hspan j hj K (O.order k) (hk.symm ▸ hi)
    exact (congrArg X.point he).symm.trans
      (X.image_branch_eq_point _ ((A.drawing.vertex_mem_pathImage_iff _ _).mpr
        (B.annularBranchAt_mem v (hspan.symm ▸ mem_univ _)))).symm
  have hIm : (X.drawing hspan).cycleImage Q = X.map '' C.disk.boundary := by
    rw [← C.image_eq_boundary]
    apply subset_antisymm
    · intro p hp
      rcases hp with ⟨u,⟨k,rfl⟩,rfl⟩|hp
      · refine ⟨_,Or.inl ⟨_,K.vertices_on_cycle (O.order k) ⟨0,rfl⟩,rfl⟩,?_⟩
        exact X.image_branch_eq_point _ ((A.drawing.vertex_mem_pathImage_iff _ _).mpr
          (B.annularBranchAt_mem (K.branch (O.order k)).start (hspan.symm ▸ mem_univ _)))
      · obtain ⟨e,hUnion⟩ := mem_iUnion.mp hp
        obtain ⟨he,hp⟩ := mem_iUnion.mp hUnion
        rw [X.drawing_edgeImage_eq hspan e (hloc he)] at hp
        obtain ⟨z,hz,rfl⟩ := hp
        have heC : e ∈ C.cycle.edgeSet \ S.edgeSet := hE ▸ he
        exact ⟨z,Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨heC.1,hz⟩⟩),rfl⟩
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := hz
      rcases hp with ⟨v,hv,rfl⟩|hp
      · exact Or.inl (hvmem v hv)
      · obtain ⟨e,he⟩ := mem_iUnion.mp hp
        obtain ⟨he,hp⟩ := mem_iUnion.mp he
        by_cases hz : e ∈ S.edgeSet
        · obtain ⟨i,hi,hs,_⟩ := X.contracted_edge_const e
            ⟨hz,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,he⟩⟩⟩
          refine Or.inl ?_
          rw [hi _ hp,← hs]
          exact hvmem _ (row_edge_ends C.cycle e he).1
        · have heQ : e ∈ Q.edgeSet := hE.symm ▸ (show e ∈ C.cycle.edgeSet \ S.edgeSet from ⟨he,hz⟩)
          refine Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨heQ,?_⟩⟩)
          rw [X.drawing_edgeImage_eq hspan e (hloc heQ)]
          exact mem_image_of_mem _ hp
  have hJ' : J.boundary = X.map '' C.disk.boundary := hJ.trans hIm
  have hreg := X.row_image_regions j J hJ'
  exact ⟨⟨Q,J,hloc,hJ.symm⟩,hE,hJ',hreg.1.symm,hreg.2.symm⟩

end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.multiple_residual_row
