import RepairCombingCutInnerInvertDisk
import RepairCombingCutOuterCapBound

open Set
namespace Q23.Repair

set_option maxHeartbeats 1000000

/-- Inversion preserves the exact graph and local edge identities. Its
continuity is needed only on actual local arcs, all avoiding the puncture. -/
noncomputable def LocalDrawing.invertAt {G : FiniteMultigraph} (d : LocalDrawing G) (c : Plane)
    (hc : ∀ e (he : e ∈ d.localEdges) t, d.edgeArc e he t ≠ c) : LocalDrawing G where
  vertexPoint := combingInvert c ∘ d.vertexPoint
  vertex_injective := (combingInvert_involutive c).injective.comp d.vertex_injective
  localEdges := d.localEdges
  edgeArc := fun e he => combingInvert c ∘ d.edgeArc e he
  arc_continuous := fun e he =>
    (continuousOn_univ.mp ((combingInvert_continuousOn c).comp
      (d.arc_continuous e he).continuousOn (fun t _ => hc e he t)))
  arc_start := fun e he => congrArg (combingInvert c) (d.arc_start e he)
  arc_end := fun e he => congrArg (combingInvert c) (d.arc_end e he)
  arc_simple := fun e he t u h => d.arc_simple e he t u ((combingInvert_involutive c).injective h)
  arc_avoids_vertices := fun e he t h₀ h₁ v h =>
    d.arc_avoids_vertices e he t h₀ h₁ v ((combingInvert_involutive c).injective h)
  arcs_intersect_at_ends := fun e f he hf hne t u h =>
    d.arcs_intersect_at_ends e f he hf hne t u ((combingInvert_involutive c).injective h)

theorem LocalDrawing.invertAt_graphImage {G : FiniteMultigraph} (d : LocalDrawing G)
    (c : Plane) (hc : ∀ e (he : e ∈ d.localEdges) t, d.edgeArc e he t ≠ c)
    (V : Set G.Vertex) (E : Set G.Edge) :
    (d.invertAt c hc).graphImage V E = combingInvert c '' d.graphImage V E := by
  simp only [LocalDrawing.graphImage,LocalDrawing.edgeImage,
    image_union,image_iUnion,LocalDrawing.invertAt, image_image, range_comp,Function.comp_apply]

theorem LocalDrawing.invertAt_pathInterior {G : FiniteMultigraph} (d : LocalDrawing G)
    (c : Plane) (hc : ∀ e (he : e ∈ d.localEdges) t, d.edgeArc e he t ≠ c)
    (P : GraphPath G) :
    (d.invertAt c hc).pathInterior P = combingInvert c '' d.pathInterior P := by
  rw [LocalDrawing.pathInterior,LocalDrawing.pathInterior,LocalDrawing.pathImage,
    LocalDrawing.pathImage,d.invertAt_graphImage,image_sdiff (combingInvert_involutive c).injective]
  simp [LocalDrawing.invertAt,image_insert_eq,image_singleton]

/-- Complementary sides exactly reverse under inversion, including the
closed boundary levels. The puncture belongs to both transformed holes. -/
theorem CombingInvertedDisk.nested {c : Plane} {O I : JordanDisk}
    (U : CombingInvertedDisk c O) (V : CombingInvertedDisk c I)
    (hOI : I.closedDisk ⊆ O.openDisk) :
    U.disk.closedDisk ⊆ V.disk.openDisk := by
  intro y hy
  by_cases h : y = c
  · subst y; exact V.center
  have hx : combingInvert c y ≠ c := fun q => h
    ((combingInvert_involutive c).injective (q.trans (combingInvert_center c).symm))
  have hy' : combingInvert c (combingInvert c y) ∈ U.disk.closedDisk := by
    rwa [combingInvert_involutive]
  have hN := (U.closed_swap _ hx).mp hy'
  have hh := (V.open_swap _ hx).mpr (fun hi => hN (hOI hi))
  rwa [combingInvert_involutive] at hh

theorem combingInvert_image_eq_preimage (c : Plane) (S : Set Plane) :
    combingInvert c '' S = combingInvert c ⁻¹' S := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change combingInvert c (combingInvert c x) ∈ S
    rwa [combingInvert_involutive]
  · intro h
    exact ⟨combingInvert c y,h,combingInvert_involutive c y⟩

theorem CombingInvertedDisk.closedAnnulus_image {c : Plane} {O I : JordanDisk}
    (U : CombingInvertedDisk c O) (V : CombingInvertedDisk c I)
    (hc : c ∈ I.openDisk) :
    closedAnnulus V.disk U.disk = combingInvert c '' closedAnnulus O I := by
  ext y
  rw [combingInvert_image_eq_preimage]
  change (y ∈ V.disk.closedDisk ∧ y ∉ U.disk.openDisk) ↔
    (combingInvert c y ∈ O.closedDisk ∧ combingInvert c y ∉ I.openDisk)
  by_cases h : y = c
  · subst y
    rw [combingInvert_center]
    exact iff_of_false (fun h => h.2 U.center) (fun h => h.2 hc)
  · have hy : combingInvert c y ≠ c :=
      fun hh => h ((combingInvert_involutive c).injective (hh.trans (combingInvert_center c).symm))
    have hV := V.closed_swap _ hy
    have hU := U.open_swap _ hy
    rw [combingInvert_involutive] at hV hU
    rw [hV,hU]
    tauto

theorem CombingInvertedDisk.openAnnulus_image {c : Plane} {O I : JordanDisk}
    (U : CombingInvertedDisk c O) (V : CombingInvertedDisk c I)
    (hc : c ∈ I.closedDisk) :
    openAnnulus V.disk U.disk = combingInvert c '' openAnnulus O I := by
  ext y
  rw [combingInvert_image_eq_preimage]
  change (y ∈ V.disk.openDisk ∧ y ∉ U.disk.closedDisk) ↔
    (combingInvert c y ∈ O.openDisk ∧ combingInvert c y ∉ I.closedDisk)
  by_cases h : y = c
  · subst y
    rw [combingInvert_center]
    exact iff_of_false (fun h => h.2 (combing_openDisk_subset_closedDisk _ U.center)) (fun h => h.2 hc)
  · have hy : combingInvert c y ≠ c :=
      fun hh => h ((combingInvert_involutive c).injective (hh.trans (combingInvert_center c).symm))
    have hV := V.open_swap _ hy
    have hU := U.closed_swap _ hy
    rw [combingInvert_involutive] at hV hU
    rw [hV,hU]
    tauto

theorem LocalAnnulusEmbedding.arc_ne_inner_point {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) {c : Plane} (hc : c ∈ A.inner.openDisk)
    (e : G.Edge) (he : e ∈ A.drawing.localEdges) (t : UnitInterval) :
    A.drawing.edgeArc e he t ≠ c := by
  intro h
  have hp : A.drawing.edgeArc e he t ∈ A.drawing.edgeImage e :=
    mem_iUnion.mpr ⟨he,t,rfl⟩
  exact (A.edges_in_annulus e he hp).2 (h ▸ hc)

noncomputable def LocalAnnulusEmbedding.invertAt {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) (c : Plane) (hc : c ∈ A.inner.openDisk)
    (U : CombingInvertedDisk c A.outer) (V : CombingInvertedDisk c A.inner) :
    LocalAnnulusEmbedding G where
  outer := V.disk
  inner := U.disk
  inner_inside := U.nested V A.inner_inside
  drawing := A.drawing.invertAt c (A.arc_ne_inner_point hc)
  edges_in_annulus := fun e he p hp => by
    have hE : (A.drawing.invertAt c (A.arc_ne_inner_point hc)).edgeImage e =
        combingInvert c '' A.drawing.edgeImage e := by
      simp [LocalDrawing.invertAt,LocalDrawing.edgeImage,image_iUnion,range_comp]
    rw [hE] at hp
    rw [U.closedAnnulus_image V hc]
    exact image_mono (A.edges_in_annulus e he) hp
  interior_complete := fun v hv e he => by
    apply A.interior_complete v _ e he
    change combingInvert c (A.drawing.vertexPoint v) ∈ openAnnulus V.disk U.disk at hv
    rw [U.openAnnulus_image V (combing_openDisk_subset_closedDisk _ hc),
      (combingInvert_involutive c).injective.mem_set_image] at hv
    exact hv

end Q23.Repair
#print axioms Q23.Repair.LocalAnnulusEmbedding.invertAt
#print axioms Q23.Repair.LocalDrawing.invertAt_pathInterior
#print axioms Q23.Repair.CombingInvertedDisk.closedAnnulus_image
