import RepairCombedDiskRow
import RepairUniformSupplyDrawing
import RepairDiskTopology
import RepairAnnularRectangularStrict

open Set
namespace Q23.Repair

private theorem latticeSeg_eq_of_bond {x y u v : Vertex} (hxy : latticeAdj x y)
    (huv : latticeAdj u v) (h : edgeOfAdjacent x y hxy = edgeOfAdjacent u v huv) :
    segment ℝ (latticePoint x) (latticePoint y) = segment ℝ (latticePoint u) (latticePoint v) := by
  have hh := congrArg Subtype.val h
  change s(x,y) = s(u,v) at hh
  rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact segment_symm _ _ _

private theorem open_latticeSeg_ne_endpoint {x y : Vertex} (hxy : latticeAdj x y)
    {p : Plane} (hp : p ∈ openSegment ℝ (latticePoint x) (latticePoint y)) :
    p ≠ latticePoint x ∧ p ≠ latticePoint y := by
  have hn : latticePoint x ≠ latticePoint y := by
    intro h
    have h1 : (x.1 : ℝ) = y.1 := congrArg Prod.fst h
    have h2 : (x.2 : ℝ) = y.2 := congrArg Prod.snd h
    have hh : x = y := Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
    simp [latticeAdj,hh] at hxy
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t,ht,rfl⟩ := hp
  exact ⟨fun h => (ne_of_gt ht.1)
    ((AffineMap.lineMap_injective ℝ hn) (h.trans (AffineMap.lineMap_apply_zero _ _).symm)),
    fun h => (ne_of_lt ht.2)
    ((AffineMap.lineMap_injective ℝ hn) (h.trans (AffineMap.lineMap_apply_one _ _).symm))⟩

private theorem band_open_seg_avoids_circle {a q : ℕ} (B : PhysicalBand a q)
    (i : Fin a) {x y : Vertex} (hxy : latticeAdj x y)
    (hx : ¬ segment ℝ (latticePoint x) (latticePoint y) ⊆ (B.railData.circle i).disk.boundary) :
    Disjoint (openSegment ℝ (latticePoint x) (latticePoint y))
      (B.railData.circle i).disk.boundary := by
  apply disjoint_left.mpr
  intro p hp hC
  let K := B.railData.circle i
  rw [← K.image_eq_boundary] at hC
  rcases hC with ⟨w,hw,hwP⟩|hE
  · rw [B.vertexPoint_eq] at hwP
    have hP : latticePoint (B.vertex w) ∈
        openSegment ℝ (latticePoint x) (latticePoint y) := hwP.symm ▸ hp
    have h := lattice_vertex_on_segment_endpoint (B.vertex w) x y hxy
      (openSegment_subset_segment _ _ _ hP)
    rcases h with h|h
    · exact (open_latticeSeg_ne_endpoint hxy hp).1 (hwP.symm.trans (congrArg latticePoint h))
    · exact (open_latticeSeg_ne_endpoint hxy hp).2 (hwP.symm.trans (congrArg latticePoint h))
  · obtain ⟨f,hf⟩ := mem_iUnion.mp hE
    obtain ⟨hf,hmem⟩ := mem_iUnion.mp hf
    rw [B.edgeImage_eq] at hmem
    by_cases hEq : edgeOfAdjacent x y hxy = B.edge f
    · apply hx
      intro z hz
      rw [← K.image_eq_boundary]
      apply Or.inr
      refine mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,?_⟩⟩
      rw [B.edgeImage_eq,← latticeSeg_eq_of_bond hxy (B.adjacent f) hEq]
      exact hz
    · have h := (uniformSupply_lattice_segments_meet_at_ends hxy (B.adjacent f)
        hEq (openSegment_subset_segment _ _ _ hp) hmem).1
      exact h.elim (open_latticeSeg_ne_endpoint hxy hp).1 (open_latticeSeg_ne_endpoint hxy hp).2

private theorem openSegment_plus_left_preconnected (x y : Plane) :
    IsPreconnected (insert x (openSegment ℝ x y)) := by
  apply ((convex_openSegment x y).isPreconnected).subset_closure
  · exact subset_insert _ _
  · rw [closure_openSegment]
    exact insert_subset_iff.mpr ⟨left_mem_segment ℝ _ _,openSegment_subset_segment _ _ _⟩

private theorem segment_in_closedSide {J : JordanDisk} {x y z : Plane}
    (hz : z ∈ segment ℝ x y)
    (havoid : Disjoint (openSegment ℝ x y) J.boundary) :
    (z ∈ J.openDisk → segment ℝ x y ⊆ J.closedDisk) ∧
    (z ∉ J.closedDisk → segment ℝ x y ⊆ J.openDiskᶜ) := by
  let T := insert z (openSegment ℝ x y)
  have hconn : IsPreconnected T := by
    rw [← insert_endpoints_openSegment] at hz
    rcases hz with h|h|h
    · subst z
      exact openSegment_plus_left_preconnected x y
    · subst z
      rw [show T = insert y (openSegment ℝ y x) by simp [T,openSegment_symm]]
      exact openSegment_plus_left_preconnected y x
    · change IsPreconnected (insert z (openSegment ℝ x y))
      rw [insert_eq_of_mem h]
      exact (convex_openSegment x y).isPreconnected
  have hcl : segment ℝ x y ⊆ closure T := by
    rw [← closure_openSegment]
    exact closure_mono (subset_insert _ _)
  have hOp : J.openDisk ⊆ J.closedDisk := by
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u,rfl⟩
  have sep (hx : z ∉ J.boundary) : Disjoint T J.boundary := by
    exact disjoint_left.mpr (by
      intro p hp hb
      rcases hp with hp|hp
      · exact hx (hp ▸ hb)
      · exact disjoint_left.mp havoid hp hb)
  constructor
  · intro hx
    have hsep := sep (fun hb => (J.boundary_eq_closed_sdiff_open ▸ hb).2 hx)
    have hcover : T ⊆ J.openDisk ∪ J.closedDiskᶜ := by
      intro p hp
      by_cases h : p ∈ J.closedDisk
      · left
        by_contra hn
        exact disjoint_left.mp hsep hp (J.boundary_eq_closed_sdiff_open.symm ▸ ⟨h,hn⟩)
      · exact Or.inr h
    have hd : Disjoint J.openDisk J.closedDiskᶜ :=
      disjoint_left.mpr fun _ ho hn => hn (hOp ho)
    have hT := hconn.subset_left_of_subset_union J.openDisk_isOpen
      J.closedDisk_isClosed.isOpen_compl hd hcover ⟨z,mem_insert _ _,hx⟩
    exact hcl.trans (closure_minimal (hT.trans hOp) J.closedDisk_isClosed)
  · intro hx
    have hsep := sep (fun hb => hx (J.boundary_eq_closed_sdiff_open ▸ hb).1)
    have hT := J.connected_avoids_boundary_outside T hconn hsep ⟨z,mem_insert _ _,hx⟩
    have hsub : J.closedDiskᶜ ⊆ J.openDiskᶜ := fun _ hn h => hn (hOp h)
    exact hcl.trans (closure_minimal (hT.trans hsub) J.openDisk_isOpen.isClosed_compl)

/-- A unit lattice bond incident strictly inside the annulus cannot cross a
boundary except at its far endpoint. This uses the actual supplied circles. -/
theorem PhysicalBand.touching_segment_in_closedAnnulus {a q : ℕ} (B : PhysicalBand a q)
    {u v : Vertex} (h : latticeAdj u v) {z : Plane}
    (hz : z ∈ segment ℝ (latticePoint u) (latticePoint v)) (hu : z ∈ B.annulus.openRegion) :
    segment ℝ (latticePoint u) (latticePoint v) ⊆ B.annulus.closedRegion := by
  let R := B.railData
  let i : Fin a := ⟨0,by have := R.circles_at_least_two; omega⟩
  let j : Fin a := ⟨a-1,by have := R.circles_at_least_two; omega⟩
  have ho := R.outer_boundary i rfl
  have hi := R.inner_boundary j (by dsimp [j]; have := R.circles_at_least_two; omega)
  have hOp (D E : JordanDisk) (h : D.closedDisk = E.closedDisk) :
      D.openDisk = E.openDisk := by
    rw [← D.interior_closedDisk_eq_openDisk,← E.interior_closedDisk_eq_openDisk,h]
  have hop := hOp _ _ ho
  have hip := hOp _ _ hi
  have huO : z ∈ (R.circle i).disk.openDisk := hop.symm ▸ hu.1
  have huI : z ∉ (R.circle j).disk.closedDisk := hi.symm ▸ hu.2
  have havoidO := band_open_seg_avoids_circle B i h (fun hb =>
    ((R.circle i).disk.boundary_eq_closed_sdiff_open ▸ hb hz).2 huO)
  have havoidI := band_open_seg_avoids_circle B j h (fun hb =>
    huI ((R.circle j).disk.boundary_eq_closed_sdiff_open ▸ hb hz).1)
  intro p hp
  exact ⟨ho ▸ (segment_in_closedSide hz havoidO).1 huO hp,
    hip ▸ (segment_in_closedSide hz havoidI).2 huI hp⟩

end Q23.Repair

#print axioms Q23.Repair.PhysicalBand.touching_segment_in_closedAnnulus
