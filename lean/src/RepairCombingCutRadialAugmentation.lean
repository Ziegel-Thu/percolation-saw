import RepairCombingCutActualStarSystem

open Set
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local notation "I" => Set.Icc (0 : ℝ) 1

namespace ActualFaceStarSystem
variable {β F : Type*} {G : Graph E β} {a : β → ℝ → E} {z : F → E}

abbrev Edge (G : Graph E β) (a : β → ℝ → E) (z : F → E) :=
  β ⊕ (Σ f, FaceIncidenceVertex G a (z f))

noncomputable def faceCenter (S : ActualFaceStarSystem G a z) (f : F) : E :=
  Q23.External.planeHomeomorph.symm (S.star f).center

theorem faceCenter_eq (S : ActualFaceStarSystem G a z) (f : F) : S.faceCenter f = z f := by
  rw [faceCenter,S.center_exact,Q23.External.planeHomeomorph.symm_apply_apply]

private theorem faceCenter_off (S : ActualFaceStarSystem G a z) (f : F) :
    S.faceCenter f ∉ Graph.pointSet G a := by
  intro h
  exact S.center_off f ⟨_,h,Q23.External.planeHomeomorph.apply_symm_apply _⟩

def augmentedLink (S : ActualFaceStarSystem G a z) :
    Edge G a z → E → E → Prop
  | .inl b, x, y => G.IsLink b x y
  | .inr ⟨f,i⟩, x, y => (x = S.faceCenter f ∧ y = i.val) ∨ (x = i.val ∧ y = S.faceCenter f)

noncomputable def augmentedGraph (S : ActualFaceStarSystem G a z) : Graph E (Edge G a z) where
  vertexSet := V(G) ∪ Set.range S.faceCenter
  IsLink := S.augmentedLink
  isLink_symm := by
    rintro (b|⟨f,i⟩) h
    · obtain ⟨x,y,he⟩ := h
      exact G.isLink_symm (show G.IsLink b x y from he).edge_mem
    · constructor
      intro x y he
      simp only [augmentedLink] at he ⊢
      tauto
  eq_or_eq_of_isLink_of_isLink := by
    rintro (b|⟨f,i⟩) x y v w h h'
    · exact G.eq_or_eq_of_isLink_of_isLink h h'
    · simp only [augmentedLink] at h h'
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  left_mem_of_isLink := by
    rintro (b|⟨f,i⟩) x y h
    · exact Or.inl h.left_mem
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨_,rfl⟩
      · exact Or.inl i.property.1

noncomputable def augmentedArc (S : ActualFaceStarSystem G a z) :
    Edge G a z → ℝ → E
  | .inl b, t => a b t
  | .inr ⟨f,i⟩, t =>
    if h : t ∈ I then Q23.External.planeHomeomorph.symm ((S.star f).arc i ⟨t,h⟩)
    else S.faceCenter f

theorem augmentedArc_val (S : ActualFaceStarSystem G a z) (f : F)
    (i : FaceIncidenceVertex G a (z f)) (t : UnitInterval) :
    S.augmentedArc (.inr ⟨f,i⟩) t.val =
      Q23.External.planeHomeomorph.symm ((S.star f).arc i t) := by
  simp [augmentedArc,t.property]

private theorem augmentedArc_start (S : ActualFaceStarSystem G a z) (f : F)
    (i : FaceIncidenceVertex G a (z f)) :
    S.augmentedArc (.inr ⟨f,i⟩) 0 = S.faceCenter f := by
  rw [show (0:ℝ) = intervalZero.val from rfl,S.augmentedArc_val,(S.star f).start,faceCenter]

private theorem augmentedArc_finish (S : ActualFaceStarSystem G a z) (f : F)
    (i : FaceIncidenceVertex G a (z f)) :
    S.augmentedArc (.inr ⟨f,i⟩) 1 = i.val := by
  rw [show (1:ℝ) = intervalOne.val from rfl,S.augmentedArc_val,(S.star f).finish,
    Q23.External.planeHomeomorph.symm_apply_apply]

private theorem on_old (S : ActualFaceStarSystem G a z) {f : F}
    {i : FaceIncidenceVertex G a (z f)} {x : E}
    (h : x ∈ Graph.edgeArc S.augmentedArc (.inr ⟨f,i⟩)) (old : x ∈ Graph.pointSet G a) :
    x = i.val := by
  obtain ⟨t,ht,rfl⟩ := h
  have eq := S.augmentedArc_val f i ⟨t,ht⟩
  have hx : (S.star f).arc i ⟨t,ht⟩ ∈ eucl '' Graph.pointSet G a := by
    refine ⟨_,old,?_⟩
    rw [eq,Q23.External.planeHomeomorph.apply_symm_apply]
  have he := congrArg Subtype.val ((S.carrier f i ⟨t,ht⟩).1 hx)
  change t = 1 at he
  rw [he,S.augmentedArc_finish]

private theorem on_center (S : ActualFaceStarSystem G a z) {f g : F}
    {i : FaceIncidenceVertex G a (z f)}
    (h : S.faceCenter g ∈ Graph.edgeArc S.augmentedArc (.inr ⟨f,i⟩)) :
    g = f := by
  obtain ⟨t,ht,e⟩ := h
  rw [S.augmentedArc_val f i ⟨t,ht⟩,faceCenter] at e
  exact (S.at_center g f i ⟨t,ht⟩ (Q23.External.planeHomeomorph.symm.injective e)).1

private theorem oldArc_in_old (drawing : Graph.IsDrawing G a) {b : β} (hb : b ∈ E(G)) :
    Graph.edgeArc a b ⊆ Graph.pointSet G a := by
  intro p hp
  exact Or.inr (Set.mem_iUnion₂.2 ⟨b,hb,hp⟩)

private theorem newInc_center (S : ActualFaceStarSystem G a z)
    (f : F) (i : FaceIncidenceVertex G a (z f)) :
    S.augmentedGraph.Inc (.inr ⟨f,i⟩) (S.faceCenter f) :=
  ⟨i.val,Or.inl ⟨rfl,rfl⟩⟩

private theorem newInc_tip (S : ActualFaceStarSystem G a z)
    (f : F) (i : FaceIncidenceVertex G a (z f)) :
    S.augmentedGraph.Inc (.inr ⟨f,i⟩) i.val :=
  ⟨S.faceCenter f,Or.inr ⟨rfl,rfl⟩⟩

private theorem old_new_inter (S : ActualFaceStarSystem G a z) (drawing : Graph.IsDrawing G a)
    {b : β} (hb : b ∈ E(G)) {f : F} {i : FaceIncidenceVertex G a (z f)} {p : E}
    (old : p ∈ Graph.edgeArc a b) (new : p ∈ Graph.edgeArc S.augmentedArc (.inr ⟨f,i⟩)) :
    p ∈ V(S.augmentedGraph) ∧ S.augmentedGraph.Inc (.inl b) p ∧
      S.augmentedGraph.Inc (.inr ⟨f,i⟩) p := by
  have ep := S.on_old new (oldArc_in_old drawing hb old)
  have hV : p ∈ V(G) := ep.symm ▸ i.property.1
  refine ⟨Or.inl hV,?_,ep.symm ▸ S.newInc_tip f i⟩
  obtain ⟨x,y,hxy⟩ := G.exists_isLink_of_mem_edgeSet hb
  rcases drawing.vertex_mem_edgeArc hxy hV old with rfl|rfl
  · exact ⟨y,hxy⟩
  · exact ⟨x,hxy.symm⟩

/-- Insert the complete labelled radial stars into the actual drawing.
The old arc parametrizations are unchanged, and all intersections are
proved at the graph level rather than assumed from the picture. -/
theorem augmentedGraph_isDrawing (S : ActualFaceStarSystem G a z)
    (drawing : Graph.IsDrawing G a) : Graph.IsDrawing S.augmentedGraph S.augmentedArc := by
  constructor
  · rintro (b|⟨f,i⟩) hb
    · have h : b ∈ E(G) := by
        obtain ⟨x,y,hxy⟩ := S.augmentedGraph.exists_isLink_of_mem_edgeSet hb
        exact (show G.IsLink b x y from hxy).edge_mem
      exact drawing.edge_param h
    · refine ⟨?_,?_,?_⟩
      · apply continuousOn_iff_continuous_restrict.mpr
        have eq : (fun t : UnitInterval => S.augmentedArc (.inr ⟨f,i⟩) t.val) =
            Q23.External.planeHomeomorph.symm ∘ (S.star f).arc i :=
          funext (S.augmentedArc_val f i)
        change Continuous (fun t : UnitInterval => S.augmentedArc (.inr ⟨f,i⟩) t.val)
        rw [eq]
        exact Q23.External.planeHomeomorph.symm.continuous.comp ((S.star f).continuous i)
      · intro t ht u hu h
        exact congrArg Subtype.val ((S.star f).injective i
          (Q23.External.planeHomeomorph.symm.injective
            ((S.augmentedArc_val f i ⟨t,ht⟩).symm.trans (h.trans (S.augmentedArc_val f i ⟨u,hu⟩)))))
      · rw [S.augmentedArc_start,S.augmentedArc_finish]
        exact Or.inl ⟨rfl,rfl⟩
  · rintro (b|⟨f,i⟩) x y p link pv pe
    · have h : G.IsLink b x y := link
      rcases pv with old|⟨g,rfl⟩
      · exact drawing.vertex_mem_edgeArc h old pe
      · exact (S.faceCenter_off g (oldArc_in_old drawing h.edge_mem pe)).elim
    · have h : p = i.val ∨ p = S.faceCenter f := by
        rcases pv with old|⟨g,rfl⟩
        · exact Or.inl (S.on_old pe (Graph.vertexSet_subset_pointSet old))
        · exact Or.inr (congrArg S.faceCenter (S.on_center pe))
      change (_ ∧ _ ∨ _ ∧ _) at link
      rcases link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h.symm
      · exact h
  · rintro (b|⟨f,i⟩) (d|⟨g,j⟩) hb hd ne p p1 p2
    · obtain ⟨x,y,hb'⟩ := S.augmentedGraph.exists_isLink_of_mem_edgeSet hb
      obtain ⟨v,w,hd'⟩ := S.augmentedGraph.exists_isLink_of_mem_edgeSet hd
      have h := drawing.edge_inter (show G.IsLink b x y from hb').edge_mem
        (show G.IsLink d v w from hd').edge_mem (fun e => ne (congrArg Sum.inl e)) p1 p2
      exact ⟨Or.inl h.1,h.2.1,h.2.2⟩
    · obtain ⟨x,y,hb'⟩ := S.augmentedGraph.exists_isLink_of_mem_edgeSet hb
      exact S.old_new_inter drawing (show G.IsLink b x y from hb').edge_mem p1 p2
    · obtain ⟨x,y,hd'⟩ := S.augmentedGraph.exists_isLink_of_mem_edgeSet hd
      obtain ⟨h1,h2,h3⟩ := S.old_new_inter drawing (show G.IsLink d x y from hd').edge_mem p2 p1
      exact ⟨h1,h3,h2⟩
    · obtain ⟨t,ht,h1⟩ := p1
      obtain ⟨u,hu,h2⟩ := p2
      have e := h1.trans h2.symm
      rw [S.augmentedArc_val f i ⟨t,ht⟩,S.augmentedArc_val g j ⟨u,hu⟩] at e
      have er := Q23.External.planeHomeomorph.symm.injective e
      by_cases hf : f = g
      · subst g
        have hij : i ≠ j := fun ee => ne (ee ▸ rfl)
        have h := (S.star f).only_common_center hij ⟨t,ht⟩ ⟨u,hu⟩ er
        have ht' : t = 0 := congrArg Subtype.val h.1
        rw [ht',S.augmentedArc_start] at h1
        subst p
        exact ⟨Or.inr ⟨_,rfl⟩,S.newInc_center f i,S.newInc_center f j⟩
      · have h := S.cross hf i j ⟨t,ht⟩ ⟨u,hu⟩ er
        have ht' : t = 1 := congrArg Subtype.val h.1
        rw [ht',S.augmentedArc_finish] at h1
        subst p
        exact ⟨Or.inl i.property.1,S.newInc_tip f i,h.2.2.symm ▸ S.newInc_tip g j⟩
end ActualFaceStarSystem
end Q23.Repair
#print axioms Q23.Repair.ActualFaceStarSystem.augmentedGraph_isDrawing
