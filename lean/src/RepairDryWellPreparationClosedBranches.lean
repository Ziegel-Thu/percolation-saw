import RepairDryWellPreparationRuns

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph}

private theorem branch_edge_ends (P : GraphPath G) {e : G.Edge} (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases P.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩

private theorem branch_local_vertex_mem (D : LocalDiskEmbedding G) (P : GraphPath G)
    (hP : P.edgeSet ⊆ D.drawing.localEdges) (hp : 0 < P.length)
    {v : G.Vertex} (hv : v ∈ P.vertexSet) : D.drawing.vertexPoint v ∈ D.disk.closedDisk := by
  obtain ⟨i,rfl⟩ := hv
  have hinc : ∃ e ∈ P.edgeSet, G.IncidentAt e (P.vertex i) := by
    by_cases h : i.val < P.length
    · let j : Fin P.length := ⟨i.val,h⟩
      have hj : j.castSucc = i := Fin.ext rfl
      refine ⟨P.edge j,⟨j,rfl⟩,?_⟩
      rw [← hj]
      exact (P.incidence j).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    · let j : Fin P.length := ⟨P.length - 1,by omega⟩
      have hj : j.succ = i := Fin.ext (by simp [j,Fin.val_succ]; have := i.isLt; omega)
      refine ⟨P.edge j,⟨j,rfl⟩,?_⟩
      rw [← hj]
      exact (P.incidence j).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  obtain ⟨e,he,hin⟩ := hinc
  have hloc := hP he
  apply D.edges_in_disk e hloc
  apply mem_iUnion.mpr
  refine ⟨hloc,?_⟩
  rcases hin with hs|ht
  · exact ⟨intervalZero,(D.drawing.arc_start e hloc).trans (congrArg D.drawing.vertexPoint hs)⟩
  · exact ⟨intervalOne,(D.drawing.arc_end e hloc).trans (congrArg D.drawing.vertexPoint ht)⟩

/-- Actual cropped cycle edges, including all edges drawn on its outer
boundary, split into disjoint closed-disc branches. Exterior singleton
vertices are not part of the resulting linkage. -/
theorem croppedCycleBranches_with_edge_cover {D : LocalDiskEmbedding G} (S : GraphCycle G)
    (hExt : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk) :
    ∃ L : PathLinkage G,
      (∀ i, (L.path i).edgeSet ⊆ S.edgeSet ∩ D.drawing.localEdges) ∧
      (∀ i, D.drawing.pathImage (L.path i) ⊆ D.disk.closedDisk) ∧
      L.image D.drawing = D.drawing.cycleImage S ∩ D.disk.closedDisk ∧
      (∀ e ∈ S.edgeSet ∩ D.drawing.localEdges, ∃ i, e ∈ (L.path i).edgeSet) := by
  classical
  obtain ⟨v,⟨i,rfl⟩,hout⟩ := hExt
  have hb : S.edge i ∉ D.drawing.localEdges := by
    intro he
    apply hout
    apply D.edges_in_disk (S.edge i) he
    apply mem_iUnion.mpr
    refine ⟨he,?_⟩
    rcases S.incidence i with h|h
    · exact ⟨intervalZero,(D.drawing.arc_start _ he).trans (congrArg D.drawing.vertexPoint h.1)⟩
    · exact ⟨intervalOne,(D.drawing.arc_end _ he).trans (congrArg D.drawing.vertexPoint h.2)⟩
  obtain ⟨P⟩ := closedEdgeBranchPartition_of_omittedEdge D.drawing.localEdges S i hb
  let I := {j : Fin P.count // D.drawing.vertexPoint (P.branch j).start ∈ D.disk.closedDisk}
  letI : Fintype I := Fintype.ofFinite I
  let E : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let L : PathLinkage G := ⟨Fintype.card I, fun i => P.branch (E i).val, by
    intro i j hij
    apply P.vertex_disjoint
    intro heq
    exact hij (E.injective (Subtype.ext heq))⟩
  have hstart (j : Fin P.count) {v : G.Vertex} (hv : v ∈ (P.branch j).vertexSet)
      (hvin : D.drawing.vertexPoint v ∈ D.disk.closedDisk) :
      D.drawing.vertexPoint (P.branch j).start ∈ D.disk.closedDisk := by
    by_cases hp : 0 < (P.branch j).length
    · exact branch_local_vertex_mem D _ (P.edges_on_cycle j |>.trans inter_subset_right)
        hp ⟨0,rfl⟩
    · obtain ⟨k,rfl⟩ := hv
      have he : k = 0 := Fin.ext (by simp; have := k.isLt; omega)
      rwa [he] at hvin
  have hclosed (i : Fin L.count) : D.drawing.pathImage (L.path i) ⊆ D.disk.closedDisk := by
    intro z hz
    rcases hz with ⟨v,hv,rfl⟩|hz
    · by_cases hp : 0 < (L.path i).length
      · exact branch_local_vertex_mem D _ (P.edges_on_cycle _ |>.trans inter_subset_right) hp hv
      · obtain ⟨k,rfl⟩ := hv
        have he : k = 0 := Fin.ext (by simp; have := k.isLt; omega)
        rw [he]
        exact (E i).property
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨hel,hze⟩ := mem_iUnion.mp he
      exact D.edges_in_disk _ (P.edges_on_cycle _ hel).2 hze
  refine ⟨L, fun i => P.edges_on_cycle _, hclosed, ?_, ?_⟩
  swap
  · rintro e ⟨he,hEL⟩
    obtain ⟨j,hj⟩ := P.cover_edges e ⟨he,hEL⟩
    have hv : D.drawing.vertexPoint (G.src e) ∈ D.disk.closedDisk :=
      D.edges_in_disk _ hEL (mem_iUnion.mpr ⟨hEL,intervalZero,D.drawing.arc_start _ hEL⟩)
    let j' : I := ⟨j,hstart j (branch_edge_ends _ hj).1 hv⟩
    refine ⟨E.symm j',?_⟩
    change e ∈ (P.branch (E (E.symm j')).val).edgeSet
    rwa [E.apply_symm_apply]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    refine ⟨?_,hclosed j hj⟩
    rcases hj with ⟨v,hv,rfl⟩|hj
    · exact Or.inl ⟨v,P.vertices_on_cycle _ hv,rfl⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hj
      obtain ⟨hel,hze⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨(P.edges_on_cycle _ hel).1,hze⟩⟩)
  · rintro z ⟨hz,hzc⟩
    rcases hz with ⟨v,hv,rfl⟩|hz
    · obtain ⟨j,hj⟩ := P.cover_vertices v hv
      let j' : I := ⟨j,hstart j hj hzc⟩
      apply mem_iUnion.mpr
      refine ⟨E.symm j',?_⟩
      change D.drawing.vertexPoint v ∈ D.drawing.pathImage (P.branch (E (E.symm j')).val)
      rw [E.apply_symm_apply]
      exact Or.inl ⟨v,hj,rfl⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨hES,hzE⟩ := mem_iUnion.mp he
      obtain ⟨hEL,_⟩ := mem_iUnion.mp hzE
      obtain ⟨j,hj⟩ := P.cover_edges e ⟨hES,hEL⟩
      have hv : D.drawing.vertexPoint (G.src e) ∈ D.disk.closedDisk := by
        exact D.edges_in_disk _ hEL (mem_iUnion.mpr ⟨hEL,intervalZero,D.drawing.arc_start _ hEL⟩)
      let j' : I := ⟨j,hstart j (branch_edge_ends _ hj).1 hv⟩
      apply mem_iUnion.mpr
      refine ⟨E.symm j',?_⟩
      change z ∈ D.drawing.pathImage (P.branch (E (E.symm j')).val)
      rw [E.apply_symm_apply]
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hj,hzE⟩⟩)

theorem croppedCycleBranches {D : LocalDiskEmbedding G} (S : GraphCycle G)
    (hExt : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk) :
    ∃ L : PathLinkage G,
      (∀ i, (L.path i).edgeSet ⊆ S.edgeSet ∩ D.drawing.localEdges) ∧
      (∀ i, D.drawing.pathImage (L.path i) ⊆ D.disk.closedDisk) ∧
      L.image D.drawing = D.drawing.cycleImage S ∩ D.disk.closedDisk := by
  obtain ⟨L,hE,hC,hI,_⟩ := croppedCycleBranches_with_edge_cover S hExt
  exact ⟨L,hE,hC,hI⟩

#print axioms croppedCycleBranches_with_edge_cover
#print axioms croppedCycleBranches
end Q23.Repair
