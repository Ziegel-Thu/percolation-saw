import RepairCombingCutAnnularNormalizationFiber
import RepairDrawingPathInclusion

open Set
namespace Q23.Repair
namespace AnnularContactFiber
set_option maxHeartbeats 500000

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

def point (i : Fin B.count) : Plane :=
  X.map (A.drawing.vertexPoint (B.branch i).start)

theorem image_branch_eq_point (i : Fin B.count) {z : Plane}
    (hz : z ∈ A.drawing.pathImage (B.branch i)) : X.map z = X.point i :=
  (X.fiber _ _).mpr (Or.inr ⟨i,hz,Or.inl ⟨_,⟨0,rfl⟩,rfl⟩⟩)

private theorem branch_image_disjoint (i j : Fin B.count) (h : i ≠ j) :
    Disjoint (A.drawing.pathImage (B.branch i)) (A.drawing.pathImage (B.branch j)) :=
  (show PathLinkage G from ⟨B.count,B.branch,B.vertex_disjoint⟩).pathImage_disjoint A.drawing h

theorem map_eq_point_iff (i : Fin B.count) (z : Plane) :
    X.map z = X.point i ↔ z ∈ A.drawing.pathImage (B.branch i) := by
  have hm : A.drawing.vertexPoint (B.branch i).start ∈ A.drawing.pathImage (B.branch i) :=
    Or.inl ⟨_,⟨0,rfl⟩,rfl⟩
  refine ⟨fun h => ?_, X.image_branch_eq_point i⟩
  rcases (X.fiber _ _).mp h with h | ⟨j,hz,hj⟩
  · exact h.symm ▸ hm
  · by_cases he : i = j
    · exact he.symm ▸ hz
    · exact (disjoint_left.mp (branch_image_disjoint i j he) hm hj).elim

theorem point_injective : Function.Injective X.point := by
  intro i j h
  have hm := (X.map_eq_point_iff j (A.drawing.vertexPoint (B.branch i).start)).mp h
  exact B.annular_branch_eq ⟨0,rfl⟩
    ((A.drawing.vertex_mem_pathImage_iff _ _).mp hm)

theorem quotient_point_src (hspan : S.vertexSet = univ) (e : G.Edge) :
    X.map (A.drawing.vertexPoint (G.src e)) = X.point ((B.annularQuotient hspan).src e) :=
  X.image_branch_eq_point _ ((A.drawing.vertex_mem_pathImage_iff _ _).mpr
    ((B.annularQuotient_src hspan e _).mp rfl))

theorem quotient_point_dst (hspan : S.vertexSet = univ) (e : G.Edge) :
    X.map (A.drawing.vertexPoint (G.dst e)) = X.point ((B.annularQuotient hspan).dst e) :=
  X.image_branch_eq_point _ ((A.drawing.vertex_mem_pathImage_iff _ _).mpr
    ((B.annularQuotient_dst hspan e _).mp rfl))

private theorem arc_branch_contact (e : G.Edge) (he : e ∈ A.drawing.localEdges)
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

private def active (A : LocalAnnulusEmbedding G) {Z : Set G.Edge}
    (B : ClosedEdgeBranchPartition Z S) (hspan : S.vertexSet = univ) :
    Set (B.annularQuotient hspan).Edge :=
  {e | (show G.Edge from e) ∈ A.drawing.localEdges ∧
    (show G.Edge from e) ∉ S.edgeSet ∩ Z}

/-- All uncontracted local edges, including quotient loops, keep their actual
image and individual identity. Only the edges collapsed to a point are not
drawn as arcs. -/
noncomputable def drawing (hspan : S.vertexSet = univ) :
    LocalDrawing (B.annularQuotient hspan) where
  vertexPoint := X.point
  vertex_injective := X.point_injective
  localEdges := active A B hspan
  edgeArc e he := X.map ∘ A.drawing.edgeArc e he.1
  arc_continuous e he := X.continuous.comp (A.drawing.arc_continuous e he.1)
  arc_start e he := (congrArg X.map (A.drawing.arc_start e he.1)).trans (X.quotient_point_src hspan e)
  arc_end e he := (congrArg X.map (A.drawing.arc_end e he.1)).trans (X.quotient_point_dst hspan e)
  arc_simple := by
    intro e he t u h
    rcases (X.fiber _ _).mp h with h'|⟨i,ht,hu⟩
    · rcases A.drawing.arc_simple e he.1 t u h' with ht|⟨ht,hends⟩
      · exact Or.inl ht
      · exact Or.inr ⟨ht,X.point_injective
          ((X.quotient_point_src hspan e).symm.trans
            ((congrArg (X.map ∘ A.drawing.vertexPoint) hends).trans
              (X.quotient_point_dst hspan e)))⟩
    · rcases arc_branch_contact (B := B) e he.1 he.2 t i ht with rfl|rfl <;>
        rcases arc_branch_contact (B := B) e he.1 he.2 u i hu with rfl|rfl
      · exact Or.inl rfl
      · refine Or.inr ⟨Or.inl ⟨rfl,rfl⟩,X.point_injective ?_⟩
        exact ((congrArg X.map (A.drawing.arc_start e he.1)).trans
          (X.quotient_point_src hspan e)).symm.trans
          (h.trans ((congrArg X.map (A.drawing.arc_end e he.1)).trans (X.quotient_point_dst hspan e)))
      · refine Or.inr ⟨Or.inr ⟨rfl,rfl⟩,X.point_injective ?_⟩
        exact ((congrArg X.map (A.drawing.arc_start e he.1)).trans
          (X.quotient_point_src hspan e)).symm.trans
          (h.symm.trans ((congrArg X.map (A.drawing.arc_end e he.1)).trans (X.quotient_point_dst hspan e)))
      · exact Or.inl rfl
  arc_avoids_vertices := by
    intro e he t h₀ h₁ i hi
    exact (arc_branch_contact (B := B) e he.1 he.2 t i ((X.map_eq_point_iff _ _).mp hi)).elim h₀ h₁
  arcs_intersect_at_ends := by
    intro e f he hf hn t u h
    rcases (X.fiber _ _).mp h with h'|⟨i,ht,hu⟩
    · exact A.drawing.arcs_intersect_at_ends e f he.1 hf.1 hn t u h'
    · exact ⟨arc_branch_contact (B := B) e he.1 he.2 t i ht,arc_branch_contact (B := B) f hf.1 hf.2 u i hu⟩

theorem drawing_edgeImage_eq (hspan : S.vertexSet = univ) (e : G.Edge)
    (he : e ∈ (X.drawing hspan).localEdges) :
    (X.drawing hspan).edgeImage e = X.map '' A.drawing.edgeImage e := by
  ext z
  constructor
  · intro hz
    obtain ⟨h,t,ht⟩ := mem_iUnion.mp hz
    exact ⟨_,mem_iUnion.mpr ⟨he.1,⟨t,rfl⟩⟩,ht⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨h,t,rfl⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨he,⟨t,rfl⟩⟩

theorem terminal_point_fixed (hspan : S.vertexSet = univ) (v : G.Vertex)
    (hv : A.drawing.vertexPoint v ∉ A.closedRegion) :
    X.point (B.annularBranchAt v (hspan.symm ▸ mem_univ _)) = A.drawing.vertexPoint v := by
  have hp := X.image_branch_eq_point _ ((A.drawing.vertex_mem_pathImage_iff _ _).mpr
    (B.annularBranchAt_mem v (hspan.symm ▸ mem_univ _)))
  exact hp.symm.trans (X.fixed _ (fun h => hv ⟨combing_openDisk_subset_closedDisk _ h.1,
    fun hh => h.2 (combing_openDisk_subset_closedDisk _ hh)⟩))

end AnnularContactFiber
end Q23.Repair

#print axioms Q23.Repair.AnnularContactFiber.drawing
#print axioms Q23.Repair.AnnularContactFiber.drawing_edgeImage_eq
#print axioms Q23.Repair.AnnularContactFiber.terminal_point_fixed
