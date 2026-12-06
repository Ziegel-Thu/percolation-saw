import RepairAnnularQuotientTrace
import RepairSaturatedJordanImage

open Set
namespace Q23.Repair.GridContactCollapse
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} (X : GridContactCollapse R)

private theorem open_le_closed' (J : JordanDisk) : J.openDisk ⊆ J.closedDisk := by
  rw [← J.interior_closedDisk_eq_openDisk]
  exact interior_subset

private theorem boundary_mem_closed (J : JordanDisk) {z : Plane} (h : z ∈ J.boundary) :
    z ∈ J.closedDisk := by
  rw [J.boundary_eq_closed_sdiff_open] at h
  exact h.1

private theorem boundary_not_open (J : JordanDisk) {z : Plane} (h : z ∈ J.boundary) :
    z ∉ J.openDisk := by
  rw [J.boundary_eq_closed_sdiff_open] at h
  exact h.2

private theorem contact_boundary (x : Fin a × Fin s) {z : Plane}
    (hz : z ∈ R.gridContactImage x) : z ∈ (R.circle x.1).disk.boundary := by
  rw [R.gridContactImage_exact,(R.circle x.1).image_eq_boundary] at hz
  exact hz.2

theorem row_regions_saturated (r : Fin a) (u v : Plane) (h : X.map u = X.map v) :
    (u ∈ (R.circle r).disk.openDisk ↔ v ∈ (R.circle r).disk.openDisk) ∧
    (u ∈ (R.circle r).disk.closedDisk ↔ v ∈ (R.circle r).disk.closedDisk) := by
  rcases (X.fiber _ _).mp h with rfl | ⟨x,hu,hv⟩
  · exact ⟨Iff.rfl,Iff.rfl⟩
  have hu' := contact_boundary x hu
  have hv' := contact_boundary x hv
  rcases lt_trichotomy x.1.val r.val with hl | he | hg
  · have out {z : Plane} (h : z ∈ (R.circle x.1).disk.boundary) :
        z ∉ (R.circle r).disk.closedDisk := fun hz =>
      boundary_not_open _ h (R.nested x.1 r hl hz)
    exact ⟨iff_of_false (fun h => out hu' (open_le_closed' _ h))
      (fun h => out hv' (open_le_closed' _ h)),iff_of_false (out hu') (out hv')⟩
  · have hxr : x.1 = r := Fin.ext he
    rw [hxr] at hu' hv'
    exact ⟨iff_of_false (boundary_not_open _ hu') (boundary_not_open _ hv'),
      iff_of_true (boundary_mem_closed _ hu') (boundary_mem_closed _ hv')⟩
  · have uo := R.nested r x.1 hg (boundary_mem_closed _ hu')
    have vo := R.nested r x.1 hg (boundary_mem_closed _ hv')
    exact ⟨iff_of_true uo vo,iff_of_true (open_le_closed' _ uo) (open_le_closed' _ vo)⟩

structure QuotientRow (r : Fin a) where
  row : EmbeddedJordanCycle X.drawing
  vertices : row.cycle.vertexSet = X.projVertex '' (R.circle r).cycle.vertexSet
  edges : X.origEdge '' row.cycle.edgeSet = (R.circle r).cycle.edgeSet ∩ X.edgeSet
  boundary : X.map '' (R.circle r).disk.boundary = row.disk.boundary
  opened : X.map '' (R.circle r).disk.openDisk = row.disk.openDisk
  closed : X.map '' (R.circle r).disk.closedDisk = row.disk.closedDisk

theorem exists_quotient_row (r : Fin a) (hs : 2 ≤ s) :
    Nonempty (X.QuotientRow r) := by
  obtain ⟨C,hV,hE⟩ := X.exists_quotient_circle r hs
  obtain ⟨J,hJ⟩ := X.drawing.exists_embeddedJordanCycle C (subset_univ _)
  have hB : X.map '' (R.circle r).disk.boundary = J.disk.boundary := by
    rw [← (R.circle r).image_eq_boundary,← J.image_eq_boundary,hJ]
    symm
    apply X.quotient_graph_image hV hE (R.circle r).edges_local
    · exact fun _ h => Or.inl (mem_iUnion.mpr ⟨r,h⟩)
    · intro e he
      obtain ⟨i,rfl⟩ := he
      rcases (R.circle r).cycle.incidence i with h | h <;>
        exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
  have sat := (R.circle r).disk.image_regions_of_saturated_boundary J.disk X.proper X.onto hB
    (fun p q h => (X.row_regions_saturated r p q h).1)
    (fun p q h => (X.row_regions_saturated r p q h).2)
  exact ⟨⟨J,hJ.symm ▸ hV,hJ.symm ▸ hE,hB,sat.1,sat.2⟩⟩

structure QuotientRail (t : Fin s) where
  path : GraphPath X.graph
  starts : path.start = X.projVertex (R.rail t).start
  finishes : path.finish = X.projVertex (R.rail t).finish
  vertices : path.vertexSet = X.projVertex '' (R.rail t).vertexSet
  edges : X.origEdge '' path.edgeSet = (R.rail t).edgeSet ∩ X.edgeSet
  image : X.drawing.pathImage path = X.map '' A.drawing.pathImage (R.rail t)

theorem exists_drawn_quotient_rail (t : Fin s) : Nonempty (X.QuotientRail t) := by
  obtain ⟨P,hs,ht,hV,hE⟩ := X.exists_quotient_rail t
  refine ⟨⟨P,hs,ht,hV,hE,?_⟩⟩
  apply X.quotient_graph_image hV hE (R.rail_edges_local t)
  · exact fun _ h => Or.inr (mem_iUnion.mpr ⟨t,h⟩)
  · intro e he
    obtain ⟨i,rfl⟩ := he
    rcases (R.rail t).incidence i with h | h <;>
      exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩

theorem quotient_row_nested {r t : Fin a} (h : r.val < t.val)
    (J : X.QuotientRow r) (K : X.QuotientRow t) :
    K.row.disk.closedDisk ⊆ J.row.disk.openDisk := by
  rw [← K.closed,← J.opened]
  exact image_mono (R.nested r t h)

#print axioms exists_quotient_row
#print axioms exists_drawn_quotient_rail
#print axioms quotient_row_nested
end
end Q23.Repair.GridContactCollapse
