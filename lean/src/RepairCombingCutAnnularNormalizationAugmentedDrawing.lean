import RepairCombingCutAnnularNormalizationAugmented

open Set
namespace Q23.Repair
namespace AnnularContactFiber
noncomputable section
set_option maxHeartbeats 700000

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

theorem augmented_old_vertex_fiber (u v : G.Vertex) :
    X.map (A.drawing.vertexPoint u) = X.map (A.drawing.vertexPoint v) ↔
      B.augVertex u = B.augVertex v := by
  constructor
  · intro h
    rcases (X.fiber _ _).mp h with h|⟨i,hu,hv⟩
    · rw [A.drawing.vertex_injective h]
    · have hu' := (A.drawing.vertex_mem_pathImage_iff _ _).mp hu
      have hv' := (A.drawing.vertex_mem_pathImage_iff _ _).mp hv
      exact congrArg B.augEquiv
        ((B.augKey_eq_inl.mpr hu').trans (B.augKey_eq_inl.mpr hv').symm)
  · intro h
    have hv : v ∈ B.augVertex ⁻¹' {B.augVertex u} := h.symm
    have hu : u ∈ B.augVertex ⁻¹' {B.augVertex u} := rfl
    rcases B.augVertex_fibers (B.augVertex u) with ⟨i,hi⟩|⟨_,hi⟩
    · rw [hi] at hu hv
      exact (X.fiber _ _).mpr (Or.inr ⟨i,
        (A.drawing.vertex_mem_pathImage_iff _ _).mpr hu,
        (A.drawing.vertex_mem_pathImage_iff _ _).mpr hv⟩)
    · rw [hi hu hv]

def augRep (x : B.augGraph.Vertex) : G.Vertex := (B.augVertex_surjective x).choose
theorem augRep_spec (x : B.augGraph.Vertex) : B.augVertex (augRep (B := B) x) = x :=
  (B.augVertex_surjective x).choose_spec

def augPoint (x : B.augGraph.Vertex) : Plane := X.map (A.drawing.vertexPoint (augRep (B := B) x))

theorem augPoint_old (v : G.Vertex) : X.augPoint (B.augVertex v) = X.map (A.drawing.vertexPoint v) :=
  (X.augmented_old_vertex_fiber _ _).mpr (augRep_spec _)

theorem augPoint_injective : Function.Injective X.augPoint := by
  intro x y h
  have he := (X.augmented_old_vertex_fiber (augRep (B := B) x) (augRep (B := B) y)).mp h
  exact (augRep_spec x).symm.trans (he.trans (augRep_spec y))

private theorem aug_arc_branch_contact (e : G.Edge) (he : e ∈ A.drawing.localEdges)
    (hne : e ∉ S.edgeSet ∩ annularWorkZeroEdges R) (t : UnitInterval) (i : Fin B.count)
    (ht : A.drawing.edgeArc e he t ∈ A.drawing.pathImage (B.branch i)) :
    t = intervalZero ∨ t = intervalOne := by
  rcases ht with ⟨v,_,hv⟩|ht
  · by_contra! h
    exact A.drawing.arc_avoids_vertices e he t h.1 h.2 v hv.symm
  · obtain ⟨f,hf⟩ := mem_iUnion.mp ht
    obtain ⟨hf,ht⟩ := mem_iUnion.mp hf
    obtain ⟨hl,u,hu⟩ := mem_iUnion.mp ht
    have hne' : e ≠ f := fun h => hne (h.symm ▸ B.edges_on_cycle i hf)
    exact (A.drawing.arcs_intersect_at_ends e f he hl hne' t u hu.symm).1

def augLocalEdges : Set B.augGraph.Edge :=
  {e | (show G.Edge from e) ∈ A.drawing.localEdges ∧
    (show G.Edge from e) ∉ S.edgeSet ∩ annularWorkZeroEdges R}

def augDrawing : LocalDrawing B.augGraph where
  vertexPoint := X.augPoint
  vertex_injective := X.augPoint_injective
  localEdges := augLocalEdges (B := B)
  edgeArc e he := X.map ∘ A.drawing.edgeArc e he.1
  arc_continuous e he := X.continuous.comp (A.drawing.arc_continuous e he.1)
  arc_start e he := (congrArg X.map (A.drawing.arc_start e he.1)).trans (X.augPoint_old _).symm
  arc_end e he := (congrArg X.map (A.drawing.arc_end e he.1)).trans (X.augPoint_old _).symm
  arc_simple := by
    intro e he t u h
    have hs := congrArg X.map (A.drawing.arc_start e he.1)
    have ht := congrArg X.map (A.drawing.arc_end e he.1)
    rcases (X.fiber _ _).mp h with h'|⟨i,h₁,h₂⟩
    · rcases A.drawing.arc_simple e he.1 t u h' with heq|⟨heq,hends⟩
      · exact Or.inl heq
      · exact Or.inr ⟨heq,congrArg B.augVertex hends⟩
    · rcases aug_arc_branch_contact (B := B) e he.1 he.2 t i h₁ with rfl|rfl <;>
        rcases aug_arc_branch_contact (B := B) e he.1 he.2 u i h₂ with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,
          (X.augmented_old_vertex_fiber _ _).mp (hs.symm.trans (h.trans ht))⟩
      · exact Or.inr ⟨Or.inr ⟨rfl,rfl⟩,
          (X.augmented_old_vertex_fiber _ _).mp (hs.symm.trans (h.symm.trans ht))⟩
      · exact Or.inl rfl
  arc_avoids_vertices := by
    intro e he t h₀ h₁ i hi
    rcases (X.fiber _ _).mp hi with h|⟨j,ht,_⟩
    · exact A.drawing.arc_avoids_vertices e he.1 t h₀ h₁ _ h
    · exact (aug_arc_branch_contact (B := B) e he.1 he.2 t j ht).elim h₀ h₁
  arcs_intersect_at_ends := by
    intro e f he hf hn t u h
    rcases (X.fiber _ _).mp h with h'|⟨i,ht,hu⟩
    · exact A.drawing.arcs_intersect_at_ends e f he.1 hf.1 hn t u h'
    · exact ⟨aug_arc_branch_contact (B := B) e he.1 he.2 t i ht,
        aug_arc_branch_contact (B := B) f hf.1 hf.2 u i hu⟩

theorem augDrawing_edgeImage (e : G.Edge) (he : e ∈ X.augDrawing.localEdges) :
    X.augDrawing.edgeImage e = X.map '' A.drawing.edgeImage e := by
  ext z
  constructor
  · intro hz
    obtain ⟨h,t,ht⟩ := mem_iUnion.mp hz
    exact ⟨_,mem_iUnion.mpr ⟨he.1,⟨t,rfl⟩⟩,ht⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨h,t,rfl⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨he,⟨t,rfl⟩⟩

end
end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.augDrawing_edgeImage
