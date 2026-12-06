import RepairGraphCrosscutSide
import RepairAdlerExteriorEar
import Schoenflies.Realization

open Set
namespace Q23.Repair
private noncomputable abbrev F := Q23.External.planeHomeomorph

private theorem base_graphImage_union_support {G : FiniteMultigraph} (d : LocalDrawing G)
    (p q : GraphPath G) (c : GraphCycle G)
    (hv : p.vertexSet ∪ q.vertexSet = c.vertexSet) (he : p.edgeSet ∪ q.edgeSet = c.edgeSet) :
    d.pathImage p ∪ d.pathImage q = d.cycleImage c := by
  ext z
  change (z ∈ d.graphImage p.vertexSet p.edgeSet ∨ z ∈ d.graphImage q.vertexSet q.edgeSet) ↔
    z ∈ d.graphImage c.vertexSet c.edgeSet
  rw [← hv,← he]
  simp only [LocalDrawing.graphImage,mem_union,mem_image,mem_iUnion]
  constructor
  · rintro ((⟨v,hv,rfl⟩ | ⟨e,he,hz⟩) | (⟨v,hv,rfl⟩ | ⟨e,he,hz⟩))
    · exact Or.inl ⟨v,Or.inl hv,rfl⟩
    · exact Or.inr ⟨e,⟨Or.inl he,hz⟩⟩
    · exact Or.inl ⟨v,Or.inr hv,rfl⟩
    · exact Or.inr ⟨e,⟨Or.inr he,hz⟩⟩
  · rintro (⟨v,hv | hv,hz⟩ | ⟨e,⟨he | he,hz⟩⟩)
    · exact Or.inl (Or.inl ⟨v,hv,hz⟩)
    · exact Or.inr (Or.inl ⟨v,hv,hz⟩)
    · exact Or.inl (Or.inr ⟨e,⟨he,hz⟩⟩)
    · exact Or.inr (Or.inr ⟨e,⟨he,hz⟩⟩)

private theorem base_graphImage_path_inter {G : FiniteMultigraph} (d : LocalDrawing G)
    (p q : GraphPath G) (h : Disjoint p.edgeSet q.edgeSet) :
    d.pathImage p ∩ d.pathImage q = d.vertexPoint '' (p.vertexSet ∩ q.vertexSet) := by
  have ends (p : GraphPath G) (e : G.Edge) (he : e ∈ p.edgeSet) :
      G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
    obtain ⟨i,rfl⟩ := he
    rcases p.incidence i with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨⟨i.castSucc,h1.symm⟩,⟨i.succ,h2.symm⟩⟩
    · exact ⟨⟨i.succ,h1.symm⟩,⟨i.castSucc,h2.symm⟩⟩
  exact drawing_graphImage_inter_of_edge_disjoint d _ _ _ _ h (ends p) (ends q)

private theorem path_endpoints_distinct {G : FiniteMultigraph} (p : GraphPath G)
    (hp : 0 < p.length) : p.start ≠ p.finish := by
  intro h
  have hh := congrArg Fin.val (p.vertex_injective h)
  change 0 = p.length at hh
  omega

/-- A genuine geometric base arc of the ear is one of the two actual
physical subpaths of the original graph circle, with its exact trace.
Its reverse is used when the cut index runs in the opposite direction. -/
theorem JordanExteriorEar.baseArc_realized_by_graph_path
    {G : FiniteMultigraph} {d : LocalDrawing G} (C : EmbeddedJordanCycle d)
    {P : Set Plane} {p q : G.Vertex}
    (R : JordanExteriorEar C.disk P (d.vertexPoint p) (d.vertexPoint q))
    (hp : p ∈ C.cycle.vertexSet) (hq : q ∈ C.cycle.vertexSet) (hne : p ≠ q) :
    ∃ B : GraphPath G, 0 < B.length ∧ B.start = p ∧ B.finish = q ∧
      B.vertexSet ⊆ C.cycle.vertexSet ∧ B.edgeSet ⊆ C.cycle.edgeSet ∧
      d.pathImage B = R.baseArc := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  have hab : a ≠ b := fun h => hne (ha.symm.trans ((congrArg C.cycle.vertex h).trans hb))
  obtain ⟨P₁,P₂,hP₁,hP₂,hs₁,hf₁,hs₂,hf₂,hE,hdis,hV,hVI⟩ :=
    graphCycle_arc_partition C.cycle a b hab
  rw [ha] at hs₁ hf₂
  rw [hb] at hf₁ hs₂
  have hE₁ : P₁.edgeSet ⊆ C.cycle.edgeSet := hE ▸ subset_union_left
  have hE₂ : P₂.edgeSet ⊆ C.cycle.edgeSet := hE ▸ subset_union_right
  have hV₁ : P₁.vertexSet ⊆ C.cycle.vertexSet := hV ▸ subset_union_left
  have hV₂ : P₂.vertexSet ⊆ C.cycle.vertexSet := hV ▸ subset_union_right
  have hu : d.pathImage P₁ ∪ d.pathImage P₂ = C.disk.boundary :=
    (base_graphImage_union_support d P₁ P₂ C.cycle hV hE).trans C.image_eq_boundary
  have hi : d.pathImage P₁ ∩ d.pathImage P₂ = {d.vertexPoint p,d.vertexPoint q} := by
    rw [base_graphImage_path_inter d P₁ P₂ hdis]
    apply Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      rcases hVI hv with rfl | rfl
      · exact Or.inl (congrArg d.vertexPoint ha)
      · exact Or.inr (congrArg d.vertexPoint hb)
    · rintro _ (rfl | rfl)
      · exact ⟨p,⟨⟨0,hs₁⟩,⟨Fin.last P₂.length,hf₂⟩⟩,rfl⟩
      · exact ⟨q,⟨⟨Fin.last P₁.length,hf₁⟩,⟨0,hs₂⟩⟩,rfl⟩
  have hArc₁ := d.drawn_path_schoenflies_arc P₁ hP₁ (hE₁.trans C.edges_local)
  have hArc₂ := (d.drawn_path_schoenflies_arc P₂ hP₂ (hE₂.trans C.edges_local)).reverse
  rw [hs₁,hf₁] at hArc₁
  rw [hs₂,hf₂] at hArc₂
  have hPair : F ⁻¹' ({d.vertexPoint p,d.vertexPoint q} : Set Plane) =
      {F.symm (d.vertexPoint p),F.symm (d.vertexPoint q)} := by
    ext z
    change (F z = d.vertexPoint p ∨ F z = d.vertexPoint q) ↔
      (z = F.symm (d.vertexPoint p) ∨ z = F.symm (d.vertexPoint q))
    constructor
    · rintro (h | h)
      · exact Or.inl (F.injective (h.trans (F.apply_symm_apply _).symm))
      · exact Or.inr (F.injective (h.trans (F.apply_symm_apply _).symm))
    · rintro (rfl | rfl)
      · exact Or.inl (F.apply_symm_apply _)
      · exact Or.inr (F.apply_symm_apply _)
  have hUA : (F ⁻¹' d.pathImage P₁) ∪ (F ⁻¹' d.pathImage P₂) = F ⁻¹' C.disk.boundary := by
    rw [← preimage_union,hu]
  have hIA : (F ⁻¹' d.pathImage P₁) ∩ (F ⁻¹' d.pathImage P₂) =
      {F.symm (d.vertexPoint p),F.symm (d.vertexPoint q)} := by
    rw [← preimage_inter,hi,hPair]
  have hUR : (F ⁻¹' R.baseArc) ∪ (F ⁻¹' R.remainingArc) = F ⁻¹' C.disk.boundary := by
    rw [← preimage_union,R.arc_union]
  have hIR : (F ⁻¹' R.baseArc) ∩ (F ⁻¹' R.remainingArc) =
      {F.symm (d.vertexPoint p),F.symm (d.vertexPoint q)} := by
    rw [← preimage_inter,R.arc_inter,hPair]
  rcases Schoenflies.two_arcs_unique hUA hIA hUR hIR hArc₁ hArc₂ R.base_arc R.remaining_arc with
    ⟨h, _⟩ | ⟨_, h⟩
  · exact ⟨P₁,hP₁,hs₁,hf₁,hV₁,hE₁,F.surjective.preimage_injective h⟩
  · obtain ⟨Q,hQl,hQs,hQf,hQv,hQe⟩ := graphPath_reverse_exists P₂
    refine ⟨Q,by omega,hQs.trans hf₂,hQf.trans hs₂,hQv.symm ▸ hV₂,hQe.symm ▸ hE₂,?_⟩
    have htrace : d.pathImage Q = d.pathImage P₂ := by unfold LocalDrawing.pathImage; rw [hQv,hQe]
    exact htrace.trans (F.surjective.preimage_injective h)

#print axioms JordanExteriorEar.baseArc_realized_by_graph_path
end Q23.Repair
