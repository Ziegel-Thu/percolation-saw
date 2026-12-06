import RepairAnnularGridCoordinates
import RepairDrawingIntersection
import RepairDiskTopology

open Set
namespace Q23.Repair

variable {G : FiniteMultigraph} {n : ℕ} {D : LocalAnnulusEmbedding G}
variable (R : WeakRailedAnnulus D (2*n+2) (2*n+2))

/-- The point-contact case on the actual drawn annulus. No row/rail
intersection, edge, or endpoint is replaced in this descent. -/
structure AnnularPointContact : Prop where
  unique : ∀ i j, (D.drawing.cycleImage (R.circle i).cycle ∩
    D.drawing.pathImage (R.rail j)).Subsingleton

noncomputable def WeakRailedAnnulus.pointPositions :
    (t : Fin (2*n+2)) → Fin (2*n+2) → Fin ((R.rail t).length+1) :=
  fun t => Classical.choose (R.circles_met_in_order t)

theorem WeakRailedAnnulus.pointPositions_mem (r t : Fin (2*n+2)) :
    (R.rail t).vertex (R.pointPositions t r) ∈ (R.circle r).cycle.vertexSet :=
  (Classical.choose_spec (R.circles_met_in_order t)).1 r

theorem WeakRailedAnnulus.pointPositions_order (r s t : Fin (2*n+2))
    (h : r.val < s.val) : (R.pointPositions t r).val < (R.pointPositions t s).val :=
  (Classical.choose_spec (R.circles_met_in_order t)).2 r s h

noncomputable def AnnularPointContact.toPointGrid (H : AnnularPointContact R) :
    AnnularPointGrid G n where
  row := fun r => (R.circle r).cycle
  rail := R.rail
  contact := fun r t => R.pointPositions t r
  contact_order := fun r s t => R.pointPositions_order r s t
  rows_disjoint := R.circle_vertices_disjoint
  rails_disjoint := R.rails_disjoint
  contact_exact := by
    intro r t
    ext v
    have hc := R.pointPositions_mem r t
    have hr : (R.rail t).vertex (R.pointPositions t r) ∈ (R.rail t).vertexSet := ⟨_,rfl⟩
    constructor
    · rintro ⟨hvC,hvR⟩
      apply Set.mem_singleton_iff.mpr
      apply D.drawing.vertex_injective
      exact H.unique r t ⟨Or.inl ⟨_,hvC,rfl⟩,Or.inl ⟨_,hvR,rfl⟩⟩
        ⟨Or.inl ⟨_,hc,rfl⟩,Or.inl ⟨_,hr,rfl⟩⟩
    · intro h
      rw [Set.mem_singleton_iff.mp h]
      exact ⟨hc,hr⟩

theorem AnnularPointContact.row_rail_edge_disjoint (H : AnnularPointContact R)
    (r t : Fin (2*n+2)) :
    Disjoint (R.circle r).cycle.edgeSet (R.rail t).edgeSet := by
  apply Set.disjoint_left.mpr
  intro e hc hr
  have he : e ∈ D.drawing.localEdges := R.rail_edges_local t hr
  have ha (u : UnitInterval) :
      D.drawing.edgeArc e he u ∈
        D.drawing.cycleImage (R.circle r).cycle ∩ D.drawing.pathImage (R.rail t) := by
    constructor
    · exact Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hc,
        Set.mem_iUnion.mpr ⟨he,⟨u,rfl⟩⟩⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hr,
        Set.mem_iUnion.mpr ⟨he,⟨u,rfl⟩⟩⟩⟩)
  let u : UnitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have hu0 : u ≠ intervalZero := by
    intro h
    have h' := congrArg Subtype.val h
    change (1/2 : ℝ) = 0 at h'
    norm_num at h'
  have hu1 : u ≠ intervalOne := by
    intro h
    have h' := congrArg Subtype.val h
    change (1/2 : ℝ) = 1 at h'
    norm_num at h'
  exact D.drawing.arc_avoids_vertices e he u hu0 hu1 (G.src e)
    ((H.unique r t (ha u) (ha intervalZero)).trans (D.drawing.arc_start e he))

private theorem diskBoundary_eq {E F : JordanDisk}
    (h : E.closedDisk = F.closedDisk) : E.boundary = F.boundary := by
  have hi : E.openDisk = F.openDisk := by
    rw [← E.interior_closedDisk_eq_openDisk, ← F.interior_closedDisk_eq_openDisk, h]
  rw [E.boundary_eq_frontier,F.boundary_eq_frontier,hi]

theorem AnnularPointContact.outer_position (H : AnnularPointContact R)
    (t : Fin (2*n+2)) : (H.toPointGrid).contact 0 t = 0 := by
  have hb := diskBoundary_eq (R.outer_boundary 0 rfl)
  have hs := R.start_on_outer t
  rw [← hb, ← (R.circle 0).image_eq_boundary] at hs
  change R.pointPositions t 0 = 0
  apply (R.rail t).vertex_injective
  apply D.drawing.vertex_injective
  exact H.unique 0 t ⟨Or.inl ⟨_,R.pointPositions_mem 0 t,rfl⟩,Or.inl ⟨_,⟨_,rfl⟩,rfl⟩⟩
    ⟨hs,Or.inl ⟨_,⟨0,rfl⟩,rfl⟩⟩

theorem AnnularPointContact.inner_position (H : AnnularPointContact R)
    (t : Fin (2*n+2)) :
    (H.toPointGrid).contact (Fin.last (2*n+1)) t = Fin.last (R.rail t).length := by
  let r : Fin (2*n+2) := Fin.last (2*n+1)
  have hb := diskBoundary_eq (R.inner_boundary r rfl)
  have hs := R.finish_on_inner t
  rw [← hb, ← (R.circle r).image_eq_boundary] at hs
  change R.pointPositions t r = Fin.last (R.rail t).length
  apply (R.rail t).vertex_injective
  apply D.drawing.vertex_injective
  exact H.unique r t ⟨Or.inl ⟨_,R.pointPositions_mem r t,rfl⟩,Or.inl ⟨_,⟨_,rfl⟩,rfl⟩⟩
    ⟨hs,Or.inl ⟨_,⟨Fin.last _,rfl⟩,rfl⟩⟩

#print axioms AnnularPointContact.toPointGrid
#print axioms AnnularPointContact.row_rail_edge_disjoint

#print axioms AnnularPointContact.outer_position
#print axioms AnnularPointContact.inner_position

end Q23.Repair
