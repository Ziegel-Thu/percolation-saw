import RepairCombingCutAnnularNormalizationAugmentedMarker

open Set
namespace Q23.Repair
noncomputable section

namespace LocalDrawing
variable {G : FiniteMultigraph}

/-- Reindex exact old edges, preserving which are actually drawn. -/
def partialAnnularSection (d : LocalDrawing G) (E : Set G.Edge) :
    LocalDrawing (G.annularSection E) where
  vertexPoint := d.vertexPoint
  vertex_injective := d.vertex_injective
  localEdges := {e | (G.annularSectionEdge E e).val ∈ d.localEdges}
  edgeArc := fun _ h => d.edgeArc _ h
  arc_continuous := fun _ h => d.arc_continuous _ h
  arc_start := fun _ h => d.arc_start _ h
  arc_end := fun _ h => d.arc_end _ h
  arc_simple := fun _ h => d.arc_simple _ h
  arc_avoids_vertices := fun _ h => d.arc_avoids_vertices _ h
  arcs_intersect_at_ends := fun _ _ he hf hn => d.arcs_intersect_at_ends _ _ he hf
    (fun h => hn ((G.annularSectionEdge E).injective (Subtype.ext h)))

theorem partialAnnularSection_edgeImage (d : LocalDrawing G) (E : Set G.Edge)
    (e : (G.annularSection E).Edge) :
    (d.partialAnnularSection E).edgeImage e = d.edgeImage (G.annularSectionEdge E e).val := by
  ext p
  constructor <;> intro h <;> obtain ⟨h,t,ht⟩ := mem_iUnion.mp h <;>
    exact mem_iUnion.mpr ⟨h,t,ht⟩

theorem partialAnnularSection_cycleImage (d : LocalDrawing G) (E : Set G.Edge)
    (C : GraphCycle (G.annularSection E)) :
    (d.partialAnnularSection E).cycleImage C = d.cycleImage C.fromAnnularSection := by
  ext x
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨⟨i,rfl⟩,hx⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨⟨i,rfl⟩,
        d.partialAnnularSection_edgeImage E (C.edge i) ▸ hx⟩⟩)
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨⟨i,rfl⟩,hx⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨C.edge i,mem_iUnion.mpr ⟨⟨i,rfl⟩,
        (d.partialAnnularSection_edgeImage E (C.edge i)).symm ▸ hx⟩⟩)
end LocalDrawing

namespace AnnularContactFiber
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

abbrev augRetained (B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S) :
    Set B.augGraph.Edge := (show Set G.Edge from annularNormalizationRetained R S)

def augAnnulus : LocalAnnulusEmbedding (B.augGraph.annularSection (augRetained B)) where
  outer := A.outer
  inner := A.inner
  inner_inside := A.inner_inside
  drawing := X.augDrawing.partialAnnularSection _
  edges_in_annulus := by
    intro e he
    rw [X.augDrawing.partialAnnularSection_edgeImage]
    let f := B.augGraph.annularSectionEdge (augRetained B) e
    have ha : f.val ∈ X.augDrawing.localEdges := he
    rw [X.augDrawing_edgeImage f.val ha]
    rintro _ ⟨p,hp,rfl⟩
    exact (X.preserves_closedRegion p).mpr (A.edges_in_annulus _ ha.1 hp)
  interior_complete := by
    intro x hx e he
    let f := B.augGraph.annularSectionEdge (augRetained B) e
    have hret : (show G.Edge from f.val) ∈ annularNormalizationRetained R S := f.property
    have he' : B.augVertex (G.src f.val) = x ∨ B.augVertex (G.dst f.val) = x := he
    have hLoc : (show G.Edge from f.val) ∈ A.drawing.localEdges := by
      rcases he' with h|h
      · have hx' : X.augPoint x ∈ A.openRegion := hx
        rw [← h,X.augPoint_old] at hx'
        exact A.interior_complete _ ((X.preserves_openRegion _).mp hx') _ (Or.inl rfl)
      · have hx' : X.augPoint x ∈ A.openRegion := hx
        rw [← h,X.augPoint_old] at hx'
        exact A.interior_complete _ ((X.preserves_openRegion _).mp hx') _ (Or.inr rfl)
    exact ⟨hLoc,fun h => hret.elim (fun hh => hh.2 h.2) (fun hh => hh.2 h.1)⟩

/-- Exact normalized local-to-full cycle transfer, retaining old drawn
boundary and vertex support. No exterior edge is added to the drawing. -/
theorem augLocal_cycle_into_annulus (C : EmbeddedJordanCycle X.augLocalRetainedDrawing) :
    ∃ Q : EmbeddedJordanCycle X.augAnnulus.drawing,
      Q.disk = C.disk ∧ Q.cycle.vertexSet = C.cycle.vertexSet := by
  let P := C.cycle.fromAnnularSection
  have hP₀ : P.edgeSet ⊆ X.augLocalRetained := C.cycle.fromAnnularSection_edgeSet
  have hP : P.edgeSet ⊆ augRetained B := fun e h => (hP₀ h).1
  let Q := P.inAnnularSection hP
  have hBack : Q.fromAnnularSection.edgeSet = P.edgeSet := by
    have he (i : Fin P.length) : Q.fromAnnularSection.edge i = P.edge i :=
      congrArg Subtype.val ((B.augGraph.annularSectionEdge (augRetained B)).apply_symm_apply _)
    ext e
    exact ⟨fun ⟨i,h⟩ => ⟨i,(he i).symm.trans h⟩,
      fun ⟨i,h⟩ => ⟨i,(he i).trans h⟩⟩
  have hloc : Q.edgeSet ⊆ X.augAnnulus.drawing.localEdges := by
    intro e he
    obtain ⟨i,rfl⟩ := he
    change (B.augGraph.annularSectionEdge (augRetained B)
      ((B.augGraph.annularSectionEdge (augRetained B)).symm ⟨P.edge i,_⟩)).val ∈ X.augDrawing.localEdges
    rw [Equiv.apply_symm_apply]
    exact (hP₀ ⟨i,rfl⟩).2
  have hImg : X.augAnnulus.drawing.cycleImage Q = C.disk.boundary := by
    change (X.augDrawing.partialAnnularSection _).cycleImage Q = _
    rw [X.augDrawing.partialAnnularSection_cycleImage]
    have him : X.augDrawing.cycleImage Q.fromAnnularSection = X.augDrawing.cycleImage P := by
      unfold LocalDrawing.cycleImage
      rw [hBack]; rfl
    rw [him]
    exact (X.augDrawing.annularSection_cycleImage X.augLocalRetained (fun _ h => h.2) C.cycle).symm.trans
      C.image_eq_boundary
  exact ⟨⟨Q,C.disk,hloc,hImg⟩,rfl,rfl⟩

end AnnularContactFiber
end
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.augAnnulus
#print axioms Q23.Repair.AnnularContactFiber.augLocal_cycle_into_annulus
