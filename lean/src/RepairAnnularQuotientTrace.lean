import RepairAnnularCompressCircles

open Set
namespace Q23.Repair.GridContactCollapse
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} (X : GridContactCollapse R)

theorem quotient_point (v : G.Vertex) :
    X.drawing.vertexPoint (X.projVertex v) = X.map (A.drawing.vertexPoint v) := X.point_proj v

theorem quotient_edge_image (e : X.graph.Edge) :
    X.drawing.edgeImage e = X.map '' A.drawing.edgeImage (X.origEdge e) := by
  ext z
  constructor
  · intro h
    obtain ⟨hl,u,hu⟩ := mem_iUnion.mp h
    exact ⟨_,mem_iUnion.mpr ⟨(X.origEdge_kept e).1,⟨u,rfl⟩⟩,hu⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨hl,u,rfl⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨mem_univ _,⟨u,rfl⟩⟩

/-- Simultaneous collapse on an exact closed graph support keeps every
surviving edge image, and each contact edge becomes its original
projected endpoint. -/
theorem quotient_graph_image {V : Set G.Vertex} {E : Set G.Edge}
    {V' : Set X.graph.Vertex} {E' : Set X.graph.Edge}
    (hv : V' = X.projVertex '' V)
    (he : X.origEdge '' E' = E ∩ X.edgeSet)
    (hl : E ⊆ A.drawing.localEdges) (hstrict : E ⊆ strictOriginalEdges R)
    (hends : ∀ e ∈ E, G.src e ∈ V ∧ G.dst e ∈ V) :
    X.drawing.graphImage V' E' = X.map '' A.drawing.graphImage V E := by
  ext z
  constructor
  · rintro (⟨v,hv',rfl⟩ | hz)
    · rw [hv] at hv'
      obtain ⟨w,hw,rfl⟩ := hv'
      exact ⟨_,Or.inl ⟨_,hw,rfl⟩,(X.quotient_point w).symm⟩
    · obtain ⟨e,h⟩ := mem_iUnion.mp hz
      obtain ⟨he',hz⟩ := mem_iUnion.mp h
      have hE : X.origEdge e ∈ E ∩ X.edgeSet := he ▸ ⟨e,he',rfl⟩
      rw [X.quotient_edge_image] at hz
      obtain ⟨w,hw,rfl⟩ := hz
      exact ⟨w,Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hE.1,hw⟩⟩),rfl⟩
  · rintro ⟨w,hw,rfl⟩
    rcases hw with ⟨v,hv',rfl⟩ | hw
    · exact Or.inl ⟨X.projVertex v,hv.symm ▸ ⟨v,hv',rfl⟩,X.quotient_point v⟩
    · obtain ⟨e,hw⟩ := mem_iUnion.mp hw
      obtain ⟨he',hw⟩ := mem_iUnion.mp hw
      by_cases hk : X.keptEdge e
      · have hm : e ∈ X.origEdge '' E' := he.symm ▸ ⟨he',hk⟩
        obtain ⟨f,hf,rfl⟩ := hm
        exact Or.inr (mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,
          (X.quotient_edge_image f).symm ▸ ⟨w,hw,rfl⟩⟩⟩)
      · have h : ∃ x, e ∈ (R.gridContact x).arc.path.edgeSet := by
          by_contra! h
          exact hk ⟨hl he',h,hstrict he'⟩
        obtain ⟨x,hx⟩ := h
        have hw' : w ∈ R.gridContactImage x :=
          Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hx,hw⟩⟩)
        have hs : A.drawing.vertexPoint (G.src e) ∈ R.gridContactImage x := by
          obtain ⟨i,rfl⟩ := hx
          rcases (R.gridContact x).arc.path.incidence i with h | h <;>
            exact Or.inl ⟨_,⟨_,h.1.symm⟩,rfl⟩
        have hf := (X.fiber _ _).mpr (Or.inr ⟨x,hs,hw'⟩)
        exact Or.inl ⟨X.projVertex (G.src e),hv.symm ▸ ⟨_,(hends e he').1,rfl⟩,
          (X.quotient_point _).trans hf⟩

#print axioms quotient_graph_image
end
end Q23.Repair.GridContactCollapse
