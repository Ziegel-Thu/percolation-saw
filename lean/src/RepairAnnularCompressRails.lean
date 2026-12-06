import RepairAnnularCompressLinear

open Set
namespace Q23.Repair.GridContactCollapse
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} (X : GridContactCollapse R)

def projectEdge (e : G.Edge) (h : X.keptEdge e) : X.graph.Edge :=
  X.edgeEnum.symm ⟨e,h⟩

theorem orig_projectEdge (e : G.Edge) (h : X.keptEdge e) :
    X.origEdge (X.projectEdge e h) = e := by simp [projectEdge,origEdge]

theorem collapsed_edge_endpoints (e : G.Edge) (x : Fin a × Fin s)
    (h : e ∈ (R.gridContact x).arc.path.edgeSet) :
    X.projVertex (G.src e) = X.projVertex (G.dst e) := by
  apply (X.projVertex_eq_iff _ _).mpr
  obtain ⟨i,rfl⟩ := h
  rcases (R.gridContact x).arc.path.incidence i with h | h <;>
    exact Or.inr ⟨x,⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩

theorem project_incidence {e : G.Edge} {v w : G.Vertex} (h : X.keptEdge e)
    (he : G.Incident e v w) :
    X.graph.Incident (X.projectEdge e h) (X.projVertex v) (X.projVertex w) := by
  change (X.projVertex (G.src (X.origEdge (X.projectEdge e h))) = X.projVertex v ∧ _) ∨ _
  have hs : X.graph.src (X.projectEdge e h) = X.projVertex (G.src e) := by
    change X.projVertex (G.src (X.origEdge (X.projectEdge e h))) = _
    rw [X.orig_projectEdge]
  have ht : X.graph.dst (X.projectEdge e h) = X.projVertex (G.dst e) := by
    change X.projVertex (G.dst (X.origEdge (X.projectEdge e h))) = _
    rw [X.orig_projectEdge]
  change (X.graph.src (X.projectEdge e h) = X.projVertex v ∧
    X.graph.dst (X.projectEdge e h) = X.projVertex w) ∨
    (X.graph.src (X.projectEdge e h) = X.projVertex w ∧
    X.graph.dst (X.projectEdge e h) = X.projVertex v)
  rw [hs,ht]
  exact he.imp (fun h => ⟨congrArg X.projVertex h.1,congrArg X.projVertex h.2⟩)
    (fun h => ⟨congrArg X.projVertex h.1,congrArg X.projVertex h.2⟩)

theorem rail_projection_convex (t : Fin s) (i j k : Fin ((R.rail t).length+1))
    (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val)
    (he : X.projVertex ((R.rail t).vertex i) = X.projVertex ((R.rail t).vertex k)) :
    X.projVertex ((R.rail t).vertex i) = X.projVertex ((R.rail t).vertex j) := by
  rcases (X.projVertex_eq_iff _ _).mp he with he | ⟨x,hi,hk⟩
  · have hik := (R.rail t).vertex_injective he
    have h' : i = j := Fin.ext (by have := congrArg Fin.val hik; omega)
    rw [h']
  · rw [(R.gridContact x).vertices] at hi hk
    have ht : x.2 = t := by
      by_contra hn
      exact Set.disjoint_left.mp (R.rails_disjoint x.2 t hn) hi.1 ⟨i,rfl⟩
    have hj' : (R.rail t).vertex j ∈ (R.gridContact x).arc.path.vertexSet := by
      rw [(R.gridContact x).vertices,ht]
      exact ⟨⟨j,rfl⟩,R.toWeakRailedAnnulus.contact_indices_convex x.1 t i k j hij hjk hi.2 hk.2⟩
    exact (X.projVertex_eq_iff _ _).mpr
      (Or.inr ⟨x,(R.gridContact x).vertices.symm ▸ hi,hj'⟩)

theorem rail_kept_iff (t : Fin s) (i : Fin (R.rail t).length) :
    X.keptEdge ((R.rail t).edge i) ↔
      X.projVertex ((R.rail t).vertex i.castSucc) ≠ X.projVertex ((R.rail t).vertex i.succ) := by
  have inc := (R.rail t).incidence i
  constructor
  · intro hh he
    rcases (X.projVertex_eq_iff _ _).mp he with he | ⟨x,hi,hk⟩
    · have h' := congrArg Fin.val ((R.rail t).vertex_injective he)
      simp at h'
    · rw [(R.gridContact x).vertices] at hi hk
      have ht : x.2 = t := by
        by_contra hn
        exact Set.disjoint_left.mp (R.rails_disjoint x.2 t hn) hi.1 ⟨i.castSucc,rfl⟩
      have h : (R.rail t).edge i ∈ (R.gridContact x).arc.path.edgeSet := by
        rw [(R.gridContact x).edges,ht]
        exact ⟨⟨i,rfl⟩,R.toWeakRailedAnnulus.contact_edges_between x.1 t
          i.castSucc i.succ i le_rfl (by simp) hi.2 hk.2⟩
      exact hh.2.1 x h
  · intro h
    refine ⟨R.rail_edges_local t ⟨i,rfl⟩,?_,Or.inr (mem_iUnion.mpr ⟨t,⟨i,rfl⟩⟩)⟩
    intro x h'
    have he := X.collapsed_edge_endpoints _ x h'
    rcases inc with q | q
    · exact h ((congrArg X.projVertex q.1).symm.trans (he.trans (congrArg X.projVertex q.2)))
    · exact h ((congrArg X.projVertex q.2).symm.trans (he.symm.trans (congrArg X.projVertex q.1)))

/-- The actual rail reduces to an original-edge-faithful simple quotient
path with exactly its projected vertices and surviving edges. -/
theorem exists_quotient_rail (t : Fin s) :
    ∃ P : GraphPath X.graph, P.start = X.projVertex (R.rail t).start ∧
      P.finish = X.projVertex (R.rail t).finish ∧
      P.vertexSet = X.projVertex '' (R.rail t).vertexSet ∧
      X.origEdge '' P.edgeSet = (R.rail t).edgeSet ∩ X.edgeSet := by
  let Q := R.rail t
  obtain ⟨P,hs,ht,hv,he⟩ := compress_linear_trace (K := X.graph) (X.projVertex ∘ Q.vertex)
    (X.rail_projection_convex t) (fun i h => X.projectEdge (Q.edge i) ((X.rail_kept_iff t i).mpr h))
    (fun i h => X.project_incidence _ (Q.incidence i))
  refine ⟨P,hs,ht,by rw [hv]; exact Set.range_comp _ _,?_⟩
  rw [he]
  ext e
  constructor
  · rintro ⟨f,⟨i,h,rfl⟩,rfl⟩
    rw [X.orig_projectEdge]
    exact ⟨⟨i,rfl⟩,(X.rail_kept_iff t i).mpr h⟩
  · rintro ⟨⟨i,rfl⟩,h⟩
    have hh := (X.rail_kept_iff t i).mp h
    exact ⟨_,⟨i,hh,rfl⟩,X.orig_projectEdge _ _⟩

#print axioms exists_quotient_rail
end
end Q23.Repair.GridContactCollapse
