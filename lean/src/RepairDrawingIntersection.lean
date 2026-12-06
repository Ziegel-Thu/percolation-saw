import RepairPlane

open Set
namespace Q23.Repair

private theorem drawing_graphImage_cases {G : FiniteMultigraph} (d : LocalDrawing G)
    {V : Set G.Vertex} {E : Set G.Edge} {x : Plane}
    (h : x ∈ d.graphImage V E) :
    (∃ v ∈ V, d.vertexPoint v = x) ∨
      ∃ e ∈ E, ∃ he : e ∈ d.localEdges, ∃ t, d.edgeArc e he t = x := by
  rcases h with h | h
  · exact Or.inl h
  · right
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
    obtain ⟨hE,h⟩ := Set.mem_iUnion.mp he
    obtain ⟨hlocal,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨t,ht⟩ := h
    exact ⟨e,hE,hlocal,t,ht⟩

/-- When the edge sets are disjoint, a geometric intersection of two
finite graph images can only be a common endpoint vertex. Explicit
vertex terms are kept, so the statement includes isolated vertices. -/
theorem drawing_graphImage_inter_of_edge_disjoint {G : FiniteMultigraph} (d : LocalDrawing G)
    (V W : Set G.Vertex) (E F : Set G.Edge) (hEF : Disjoint E F)
    (hE : ∀ e ∈ E, G.src e ∈ V ∧ G.dst e ∈ V)
    (hF : ∀ e ∈ F, G.src e ∈ W ∧ G.dst e ∈ W) :
    d.graphImage V E ∩ d.graphImage W F = d.vertexPoint '' (V ∩ W) := by
  have endpoint {A : Set G.Vertex} {B : Set G.Edge}
      (hAB : ∀ e ∈ B, G.src e ∈ A ∧ G.dst e ∈ A)
      (e : G.Edge) (heB : e ∈ B) (he : e ∈ d.localEdges) (t : UnitInterval)
      (ht : t = intervalZero ∨ t = intervalOne) :
      ∃ v ∈ A, d.vertexPoint v = d.edgeArc e he t := by
    rcases ht with rfl | rfl
    · exact ⟨G.src e,(hAB e heB).1,(d.arc_start e he).symm⟩
    · exact ⟨G.dst e,(hAB e heB).2,(d.arc_end e he).symm⟩
  have arc_hits_vertex (e : G.Edge) (he : e ∈ d.localEdges) (t : UnitInterval)
      (v : G.Vertex) (h : d.edgeArc e he t = d.vertexPoint v) :
      t = intervalZero ∨ t = intervalOne := by
    by_contra! ht
    exact d.arc_avoids_vertices e he t ht.1 ht.2 v h
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    have finish (a : G.Vertex) (ha : a ∈ V) (hax : d.vertexPoint a = x)
        (b : G.Vertex) (hb : b ∈ W) (hbx : d.vertexPoint b = x) :
        x ∈ d.vertexPoint '' (V ∩ W) := by
      have he : a = b := d.vertex_injective (hax.trans hbx.symm)
      exact ⟨a,⟨ha,he.symm ▸ hb⟩,hax⟩
    rcases drawing_graphImage_cases d hx with ⟨a,ha,hax⟩ | ⟨e,heE,he,t,ht⟩ <;>
      rcases drawing_graphImage_cases d hy with ⟨b,hb,hbx⟩ | ⟨f,hfF,hf,u,hu⟩
    · exact finish a ha hax b hb hbx
    · obtain ⟨b,hb,hbx⟩ := endpoint hF f hfF hf u (arc_hits_vertex _ hf _ a (hu.trans hax.symm))
      exact finish a ha hax b hb (hbx.trans hu)
    · obtain ⟨a,ha,hax⟩ := endpoint hE e heE he t (arc_hits_vertex _ he _ b (ht.trans hbx.symm))
      exact finish a ha (hax.trans ht) b hb hbx
    · have hne : e ≠ f := by
        intro h
        exact Set.disjoint_left.mp hEF heE (h ▸ hfF)
      obtain ⟨ht',hu'⟩ := d.arcs_intersect_at_ends e f he hf hne t u (ht.trans hu.symm)
      obtain ⟨a,ha,hax⟩ := endpoint hE e heE he t ht'
      obtain ⟨b,hb,hbx⟩ := endpoint hF f hfF hf u hu'
      exact finish a ha (hax.trans ht) b hb (hbx.trans hu)
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    exact ⟨Or.inl ⟨a,ha,rfl⟩,Or.inl ⟨a,hb,rfl⟩⟩

private theorem path_edge_endpoint_mem {G : FiniteMultigraph} (p : GraphPath G)
    (e : G.Edge) (he : e ∈ p.edgeSet) : G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases p.incidence i with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨⟨i.castSucc,h1.symm⟩,⟨i.succ,h2.symm⟩⟩
  · exact ⟨⟨i.succ,h1.symm⟩,⟨i.castSucc,h2.symm⟩⟩

private theorem cycle_edge_endpoint_mem {G : FiniteMultigraph} (c : GraphCycle G)
    (e : G.Edge) (he : e ∈ c.edgeSet) : G.src e ∈ c.vertexSet ∧ G.dst e ∈ c.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases c.incidence i with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨⟨i,h1.symm⟩,⟨_,h2.symm⟩⟩
  · exact ⟨⟨_,h1.symm⟩,⟨i,h2.symm⟩⟩

theorem drawing_path_cycle_inter_of_edge_disjoint {G : FiniteMultigraph}
    (d : LocalDrawing G) (p : GraphPath G) (c : GraphCycle G)
    (h : Disjoint p.edgeSet c.edgeSet) :
    d.pathImage p ∩ d.cycleImage c = d.vertexPoint '' (p.vertexSet ∩ c.vertexSet) :=
  drawing_graphImage_inter_of_edge_disjoint d _ _ _ _ h (path_edge_endpoint_mem p)
    (cycle_edge_endpoint_mem c)

#print axioms drawing_graphImage_inter_of_edge_disjoint
#print axioms drawing_path_cycle_inter_of_edge_disjoint
end Q23.Repair
