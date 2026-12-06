import RepairAnnularContactBranch

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph}

private theorem drawing_cases (d : LocalDrawing G)
    {V : Set G.Vertex} {E : Set G.Edge} {z : Plane} (h : z ∈ d.graphImage V E) :
    (∃ v ∈ V, d.vertexPoint v = z) ∨
      ∃ e ∈ E, ∃ he : e ∈ d.localEdges, ∃ u, d.edgeArc e he u = z := by
  rcases h with h | h
  · exact Or.inl h
  · obtain ⟨e,h⟩ := mem_iUnion.mp h
    obtain ⟨he,h⟩ := mem_iUnion.mp h
    obtain ⟨hl,h⟩ := mem_iUnion.mp h
    obtain ⟨u,hu⟩ := h
    exact Or.inr ⟨e,he,hl,u,hu⟩

/-- The physical intersection of two closed graph supports is the drawing
of their exact common original vertices and edges, including shared arcs. -/
theorem LocalDrawing.graphImage_inter_exact (d : LocalDrawing G)
    (V W : Set G.Vertex) (E F : Set G.Edge)
    (hE : ∀ e ∈ E, G.src e ∈ V ∧ G.dst e ∈ V)
    (hF : ∀ e ∈ F, G.src e ∈ W ∧ G.dst e ∈ W) :
    d.graphImage V E ∩ d.graphImage W F = d.graphImage (V ∩ W) (E ∩ F) := by
  ext z
  have commonVertex (v w : G.Vertex) (hv : v ∈ V) (hw : w ∈ W)
      (hvz : d.vertexPoint v = z) (hwz : d.vertexPoint w = z) :
      z ∈ d.graphImage (V ∩ W) (E ∩ F) := by
    have he := d.vertex_injective (hvz.trans hwz.symm)
    exact Or.inl ⟨v,⟨hv,he.symm ▸ hw⟩,hvz⟩
  have endpoint (e : G.Edge) (h : e ∈ d.localEdges) (u : UnitInterval)
      (hu : u = intervalZero ∨ u = intervalOne) {A : Set G.Vertex}
      (ha : G.src e ∈ A ∧ G.dst e ∈ A) :
      ∃ v ∈ A, d.vertexPoint v = d.edgeArc e h u := by
    rcases hu with rfl | rfl
    · exact ⟨_,ha.1,(d.arc_start e h).symm⟩
    · exact ⟨_,ha.2,(d.arc_end e h).symm⟩
  constructor
  · rintro ⟨hv,hw⟩
    rcases drawing_cases d hv with ⟨v,hv,hvz⟩ | ⟨e,he,hel,u,hu⟩ <;>
      rcases drawing_cases d hw with ⟨w,hw,hwz⟩ | ⟨f,hf,hfl,v,hv⟩
    · exact commonVertex _ _ hv hw hvz hwz
    · have h : v = intervalZero ∨ v = intervalOne := by
        by_contra! h
        exact d.arc_avoids_vertices f hfl v h.1 h.2 _ (hv.trans hvz.symm)
      obtain ⟨w,hw,hwz⟩ := endpoint f hfl v h (hF f hf)
      exact commonVertex _ _ ‹_ ∈ V› hw hvz (hwz.trans hv)
    · have h : u = intervalZero ∨ u = intervalOne := by
        by_contra! h
        exact d.arc_avoids_vertices e hel u h.1 h.2 _ (hu.trans hwz.symm)
      obtain ⟨v,hv,hvz⟩ := endpoint e hel u h (hE e he)
      exact commonVertex _ _ hv hw (hvz.trans hu) hwz
    · by_cases h : e = f
      · subst f
        exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr
          ⟨⟨he,hf⟩,mem_iUnion.mpr ⟨hel,⟨u,hu⟩⟩⟩⟩)
      · obtain ⟨hU,hV⟩ := d.arcs_intersect_at_ends e f hel hfl h u v (hu.trans hv.symm)
        obtain ⟨x,hx,hxz⟩ := endpoint e hel u hU (hE e he)
        obtain ⟨y,hy,hyz⟩ := endpoint f hfl v hV (hF f hf)
        exact commonVertex _ _ hx hy (hxz.trans hu) (hyz.trans hv)
  · rintro (⟨v,⟨hv,hw⟩,rfl⟩ | h)
    · exact ⟨Or.inl ⟨v,hv,rfl⟩,Or.inl ⟨v,hw,rfl⟩⟩
    · obtain ⟨e,h⟩ := mem_iUnion.mp h
      obtain ⟨⟨he,hf⟩,h⟩ := mem_iUnion.mp h
      exact ⟨Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,h⟩⟩),
        Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hf,h⟩⟩)⟩

theorem AnnularPhysicalContact.image_exact {D : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : WeakRailedAnnulus D a s} {r : Fin a} {t : Fin s}
    (C : AnnularPhysicalContact R r t) :
    D.drawing.pathImage C.arc.path =
      D.drawing.pathImage (R.rail t) ∩ D.drawing.cycleImage (R.circle r).cycle := by
  unfold LocalDrawing.pathImage LocalDrawing.cycleImage
  rw [C.vertices,C.edges]
  symm
  apply LocalDrawing.graphImage_inter_exact
  · intro e he
    obtain ⟨i,rfl⟩ := he
    rcases (R.rail t).incidence i with h | h <;>
      exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
  · intro e he
    obtain ⟨i,rfl⟩ := he
    rcases (R.circle r).cycle.incidence i with h | h <;>
      exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩

#print axioms LocalDrawing.graphImage_inter_exact
#print axioms AnnularPhysicalContact.image_exact
end Q23.Repair
