import RepairDryWellPreparationComponents

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph}

private theorem incident_path_vertex_indices (P : GraphPath G) (i : Fin P.length)
    (j : Fin (P.length+1)) (h : G.IncidentAt (P.edge i) (P.vertex j)) :
    i.castSucc = j ∨ i.succ = j := by
  rcases P.incidence i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact h.elim (fun he => Or.inl (P.vertex_injective (h₁.symm.trans he)))
      (fun he => Or.inr (P.vertex_injective (h₂.symm.trans he)))
  · exact h.elim (fun he => Or.inr (P.vertex_injective (h₁.symm.trans he)))
      (fun he => Or.inl (P.vertex_injective (h₂.symm.trans he)))

private theorem two_edges_imply_nonendpoint (P : GraphPath G) (j : Fin (P.length+1))
    (hj : j = 0 ∨ j = Fin.last P.length) (e f : G.Edge)
    (he : e ∈ P.edgeSet) (hf : f ∈ P.edgeSet)
    (he' : G.IncidentAt e (P.vertex j)) (hf' : G.IncidentAt f (P.vertex j)) : e = f := by
  obtain ⟨i,rfl⟩ := he
  obtain ⟨k,rfl⟩ := hf
  apply congrArg P.edge
  apply Fin.ext
  have h₁ := i.isLt
  have h₂ := k.isLt
  rcases hj with rfl|rfl <;>
    rcases incident_path_vertex_indices P i _ he' with hi|hi <;>
    rcases incident_path_vertex_indices P k _ hf' with hk|hk <;>
    have hv₁ := congrArg Fin.val hi <;>
    have hv₂ := congrArg Fin.val hk <;>
    simp at hv₁ hv₂ <;> omega

private theorem cycle_has_two_distinct_incident_edges (S : GraphCycle G) (v : G.Vertex)
    (hv : v ∈ S.vertexSet) :
    ∃ e ∈ S.edgeSet, ∃ f ∈ S.edgeSet,
      e ≠ f ∧ G.IncidentAt e v ∧ G.IncidentAt f v := by
  obtain ⟨i,rfl⟩ := hv
  let p : Fin S.length := ⟨if i.val = 0 then S.length-1 else i.val-1, by
    have hi := i.isLt
    have hn := S.length_ge_two
    split <;> omega⟩
  have hprev : cycleNext S.length (by have := S.length_ge_two; omega) p = i := by
    apply Fin.ext
    change (p.val+1)%S.length = i.val
    have hi := i.isLt
    have hn := S.length_ge_two
    by_cases h : i.val = 0
    · have hp : p.val+1 = S.length := by simp [p,h]; omega
      rw [hp,Nat.mod_self,h]
    · have hp : p.val+1 = i.val := by simp [p,h]; omega
      rw [hp,Nat.mod_eq_of_lt hi]
  refine ⟨S.edge i,⟨i,rfl⟩,S.edge p,⟨p,rfl⟩,?_,?_,?_⟩
  · intro he
    have hi := congrArg Fin.val (S.edge_injective he)
    have hn := S.length_ge_two
    change i.val = (if i.val = 0 then S.length-1 else i.val-1) at hi
    split at hi <;> omega
  · exact (S.incidence i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  · rw [← hprev]
    exact (S.incidence p).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

private theorem linkage_cover_incidentEdge {D : LocalDiskEmbedding G} {S : GraphCycle G}
    (L : PathLinkage G) (hcov : ∀ e ∈ S.edgeSet ∩ D.drawing.localEdges, ∃ i, e ∈ (L.path i).edgeSet)
    (i : Fin L.count) (v : G.Vertex) (hv : v ∈ (L.path i).vertexSet)
    (hvin : D.drawing.vertexPoint v ∈ D.disk.openDisk)
    (e : G.Edge) (he : e ∈ S.edgeSet) (hei : G.IncidentAt e v) : e ∈ (L.path i).edgeSet := by
  obtain ⟨j,jmem⟩ := hcov e ⟨he,D.interior_complete _ hvin e hei⟩
  obtain ⟨k,rfl⟩ := jmem
  have hj : v ∈ (L.path j).vertexSet := by
    rcases (L.path j).incidence k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact hei.elim (fun h => ⟨_,h₁.symm.trans h⟩) (fun h => ⟨_,h₂.symm.trans h⟩)
    · exact hei.elim (fun h => ⟨_,h₁.symm.trans h⟩) (fun h => ⟨_,h₂.symm.trans h⟩)
  have hji : i = j := by
    by_contra h
    exact disjoint_left.mp (L.disjoint_vertices i j h) hv hj
  subst j
  exact ⟨k,rfl⟩

/-- Whole-disc branch endpoints lie on the outer Jordan boundary, including
singleton branches. At an open-disk endpoint both distinct cycle edges are
local by incidence completeness, so maximality puts both in that branch,
contradicting the endpoint's degree at most one. -/
theorem croppedCycleBranches_endpoints {D : LocalDiskEmbedding G} (S : GraphCycle G)
    (hExt : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk) :
    ∃ L : PathLinkage G,
      (∀ i, (L.path i).edgeSet ⊆ S.edgeSet ∩ D.drawing.localEdges) ∧
      (∀ i, D.drawing.pathImage (L.path i) ⊆ D.disk.closedDisk) ∧
      (L.image D.drawing = D.drawing.cycleImage S ∩ D.disk.closedDisk) ∧
      (∀ e ∈ S.edgeSet ∩ D.drawing.localEdges, ∃ i, e ∈ (L.path i).edgeSet) ∧
      (∀ i, D.drawing.vertexPoint (L.path i).start ∈ D.disk.boundary ∧
        D.drawing.vertexPoint (L.path i).finish ∈ D.disk.boundary) := by
  obtain ⟨L,hE,hC,hI,hcov⟩ := croppedCycleBranches_with_edge_cover S hExt
  refine ⟨L,hE,hC,hI,hcov,?_⟩
  have hbound (i : Fin L.count) (j : Fin ((L.path i).length+1))
      (hj : j = 0 ∨ j = Fin.last (L.path i).length) :
      D.drawing.vertexPoint ((L.path i).vertex j) ∈ D.disk.boundary := by
    let v := (L.path i).vertex j
    have hv := (show v ∈ (L.path i).vertexSet from ⟨j,rfl⟩)
    have hpoint : D.drawing.vertexPoint v ∈ D.drawing.pathImage (L.path i) := Or.inl ⟨_,hv,rfl⟩
    rw [D.disk.boundary_eq_closed_sdiff_open]
    refine ⟨hC i hpoint,?_⟩
    intro hvin
    have hvS : v ∈ S.vertexSet := by
      have h := (show D.drawing.vertexPoint v ∈ L.image D.drawing from mem_iUnion.mpr ⟨i,hpoint⟩)
      rw [hI] at h
      rcases h.1 with ⟨u,hu,huv⟩|he
      · exact (D.drawing.vertex_injective huv) ▸ hu
      · obtain ⟨e,he⟩ := mem_iUnion.mp he
        obtain ⟨hes,he⟩ := mem_iUnion.mp he
        obtain ⟨hel,t,ht⟩ := mem_iUnion.mp he
        have hd : G.src e = v ∨ G.dst e = v := by
          by_cases h0 : t = intervalZero
          · subst t
            exact Or.inl (D.drawing.vertex_injective ((D.drawing.arc_start e hel).symm.trans ht))
          · by_cases h1 : t = intervalOne
            · subst t
              exact Or.inr (D.drawing.vertex_injective ((D.drawing.arc_end e hel).symm.trans ht))
            · exact (D.drawing.arc_avoids_vertices e hel t h0 h1 v ht).elim
        obtain ⟨k,rfl⟩ := hes
        rcases S.incidence k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
          rcases hd with hd|hd
        · exact ⟨_,h₁.symm.trans hd⟩
        · exact ⟨_,h₂.symm.trans hd⟩
        · exact ⟨_,h₁.symm.trans hd⟩
        · exact ⟨_,h₂.symm.trans hd⟩
    obtain ⟨e,he,f,hf,hef,hei,hfi⟩ := cycle_has_two_distinct_incident_edges S v hvS
    have heP := linkage_cover_incidentEdge L hcov i v hv hvin e he hei
    have hfP := linkage_cover_incidentEdge L hcov i v hv hvin f hf hfi
    exact hef (two_edges_imply_nonendpoint _ j hj e f heP hfP hei hfi)
  exact fun i => ⟨hbound i _ (Or.inl rfl),hbound i _ (Or.inr rfl)⟩

/-- Exact whole-disc branch decomposition, with both endpoint and maximal
component identities verified for the same branch family. -/
theorem croppedCycleBranches_full {D : LocalDiskEmbedding G} (S : GraphCycle G)
    (hExt : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk) :
    ∃ L : PathLinkage G,
      (∀ i, (L.path i).edgeSet ⊆ S.edgeSet ∩ D.drawing.localEdges) ∧
      (∀ i, D.drawing.pathImage (L.path i) ⊆ D.disk.closedDisk) ∧
      (L.image D.drawing = D.drawing.cycleImage S ∩ D.disk.closedDisk) ∧
      (∀ e ∈ S.edgeSet ∩ D.drawing.localEdges, ∃ i, e ∈ (L.path i).edgeSet) ∧
      (∀ i, D.drawing.vertexPoint (L.path i).start ∈ D.disk.boundary ∧
        D.drawing.vertexPoint (L.path i).finish ∈ D.disk.boundary) ∧
      diskSegments (D.drawing.cycleImage S) D.disk =
        range (fun i => D.drawing.pathImage (L.path i)) := by
  obtain ⟨L,hE,hC,hI,hcov,hends⟩ := croppedCycleBranches_endpoints S hExt
  refine ⟨L,hE,hC,hI,hcov,hends,?_⟩
  calc
    diskSegments (D.drawing.cycleImage S) D.disk =
        diskSegments (L.image D.drawing) D.disk := by
      unfold diskSegments
      rw [hI, inter_assoc, inter_self]
    _ = _ := L.diskSegments_eq_pathImage_range D
      (fun i => (hE i).trans inter_subset_right) hC

#print axioms croppedCycleBranches_endpoints
#print axioms croppedCycleBranches_full
end Q23.Repair
