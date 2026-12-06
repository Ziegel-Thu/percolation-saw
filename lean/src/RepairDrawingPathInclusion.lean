import RepairDrawingIntersection

open Set
namespace Q23.Repair

private theorem path_edge_ends_mem_inclusion {G : FiniteMultigraph} (p : GraphPath G)
    {e : G.Edge} (he : e ∈ p.edgeSet) : G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases p.incidence i with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨⟨i.castSucc,ha.symm⟩,⟨i.succ,hb.symm⟩⟩
  · exact ⟨⟨i.succ,ha.symm⟩,⟨i.castSucc,hb.symm⟩⟩

/-- An original vertex lies in the drawn path exactly when that physical
vertex is in the path, even when the path is a singleton. -/
theorem LocalDrawing.vertex_mem_pathImage_iff {G : FiniteMultigraph}
    (d : LocalDrawing G) (p : GraphPath G) (v : G.Vertex) :
    d.vertexPoint v ∈ d.pathImage p ↔ v ∈ p.vertexSet := by
  constructor
  · rintro (⟨w, hw, heq⟩ | h)
    · exact d.vertex_injective heq ▸ hw
    · obtain ⟨e, he⟩ := mem_iUnion.mp h
      obtain ⟨heP, h⟩ := mem_iUnion.mp he
      obtain ⟨hl, t, ht⟩ := mem_iUnion.mp h
      have hend : t = intervalZero ∨ t = intervalOne := by
        by_contra! hne
        exact d.arc_avoids_vertices e hl t hne.1 hne.2 v ht
      rcases hend with rfl | rfl
      · exact d.vertex_injective ((d.arc_start e hl).symm.trans ht) ▸ (path_edge_ends_mem_inclusion p heP).1
      · exact d.vertex_injective ((d.arc_end e hl).symm.trans ht) ▸ (path_edge_ends_mem_inclusion p heP).2
  · intro hv
    exact Or.inl ⟨v,hv,rfl⟩

/-- Inclusion of actual geometric paths implies inclusion of the original
vertex and edge labels; for edges use an interior point, which rules out
confusing paths made of different parallel edges. -/
theorem LocalDrawing.path_support_subset_of_image_subset {G : FiniteMultigraph}
    (d : LocalDrawing G) (p q : GraphPath G)
    (hpl : p.edgeSet ⊆ d.localEdges) (h : d.pathImage p ⊆ d.pathImage q) :
    p.vertexSet ⊆ q.vertexSet ∧ p.edgeSet ⊆ q.edgeSet := by
  refine ⟨fun v hv => (d.vertex_mem_pathImage_iff q v).mp (h ((d.vertex_mem_pathImage_iff p v).mpr hv)),?_⟩
  intro e he
  let t : UnitInterval := ⟨1/2,by norm_num⟩
  have ht0 : t ≠ intervalZero := by
    intro hh
    have := congrArg Subtype.val hh
    norm_num [t,intervalZero] at this
  have ht1 : t ≠ intervalOne := by
    intro hh
    have := congrArg Subtype.val hh
    norm_num [t,intervalOne] at this
  have hmid : d.edgeArc e (hpl he) t ∈ d.pathImage p :=
    Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,mem_iUnion.mpr ⟨hpl he,t,rfl⟩⟩⟩)
  rcases h hmid with ⟨v,_,hEq⟩ | hh
  · exact (d.arc_avoids_vertices _ _ _ ht0 ht1 v hEq.symm).elim
  · obtain ⟨f,hf⟩ := mem_iUnion.mp hh
    obtain ⟨hfQ,hf⟩ := mem_iUnion.mp hf
    obtain ⟨hl,u,hEq⟩ := mem_iUnion.mp hf
    by_contra hn
    have hef : e ≠ f := fun hh => hn (hh.symm ▸ hfQ)
    exact (d.arcs_intersect_at_ends e f _ hl hef t u hEq.symm).1.elim ht0 ht1

/-- A nontrivial path has no isolated vertex, so equal original edge
supports force equal vertex supports. -/
theorem GraphPath.vertexSet_eq_of_edgeSet_eq_of_pos {G : FiniteMultigraph}
    (p q : GraphPath G) (hp : 0 < p.length) (hq : 0 < q.length)
    (h : p.edgeSet = q.edgeSet) : p.vertexSet = q.vertexSet := by
  have one (p q : GraphPath G) (hp : 0 < p.length) (h : p.edgeSet ⊆ q.edgeSet) :
      p.vertexSet ⊆ q.vertexSet := by
    rintro x ⟨j,rfl⟩
    by_cases hj : j.val < p.length
    · let e : Fin p.length := ⟨j.val,hj⟩
      have ht : e.castSucc = j := Fin.ext rfl
      have he := path_edge_ends_mem_inclusion q (h (show p.edge e ∈ p.edgeSet from ⟨e,rfl⟩))
      rcases p.incidence e with ⟨ha,_⟩|⟨_,ha⟩
      · exact ht ▸ ha ▸ he.1
      · exact ht ▸ ha ▸ he.2
    · let e : Fin p.length := ⟨p.length-1,by omega⟩
      have ht : e.succ = j := Fin.ext (by have := j.isLt; change p.length - 1 + 1 = j.val; omega)
      have he := path_edge_ends_mem_inclusion q (h (show p.edge e ∈ p.edgeSet from ⟨e,rfl⟩))
      rcases p.incidence e with ⟨_,ha⟩|⟨ha,_⟩
      · exact ht ▸ ha ▸ he.2
      · exact ht ▸ ha ▸ he.1
  exact Subset.antisymm (one p q hp h.le) (one q p hq h.ge)

theorem LocalDrawing.path_edgeSet_strict_of_image_strict {G : FiniteMultigraph}
    (d : LocalDrawing G) (p q : GraphPath G)
    (hp : 0 < p.length) (hq : 0 < q.length) (hl : p.edgeSet ⊆ d.localEdges)
    (h : d.pathImage p ⊂ d.pathImage q) : p.edgeSet ⊂ q.edgeSet := by
  refine ssubset_iff_subset_ne.mpr ⟨(d.path_support_subset_of_image_subset p q hl h.le).2,?_⟩
  intro he
  have hv := p.vertexSet_eq_of_edgeSet_eq_of_pos q hp hq he
  exact (ssubset_iff_subset_ne.mp h).2 (by unfold LocalDrawing.pathImage; rw [hv,he])

#print axioms GraphPath.vertexSet_eq_of_edgeSet_eq_of_pos
#print axioms LocalDrawing.path_edgeSet_strict_of_image_strict
#print axioms LocalDrawing.vertex_mem_pathImage_iff
#print axioms LocalDrawing.path_support_subset_of_image_subset
end Q23.Repair
