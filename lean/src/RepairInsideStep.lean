import RepairLatticeSegments
import RepairDiskTopology
import RepairCircleIntersection

namespace Q23.Repair

open Set

/-- If the open part of a segment avoids a disk's boundary, and its initial
endpoint is strictly inside, its entire closed segment stays in the disk. -/
private theorem inside_segment_of_open_avoids_boundary
    (D : JordanDisk) (hD : IsOpen D.openDisk) (x y : Plane)
    (hx : x ∈ D.openDisk)
    (havoid : Disjoint (openSegment ℝ x y) D.boundary) :
    segment ℝ x y ⊆ D.closedDisk ∧
      (y ∈ D.openDisk ∨ y ∈ D.boundary) := by
  have hopen_sub : D.openDisk ⊆ D.closedDisk := by
    rintro z ⟨u, hu, rfl⟩
    exact ⟨u, rfl⟩
  have hxnot : x ∉ D.boundary := by
    rw [D.boundary_eq_closed_sdiff_open]
    exact fun hb => hb.2 hx
  let T := insert x (openSegment ℝ x y)
  have hxclosure : x ∈ closure (openSegment ℝ x y) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ x y)
  have hTconn : IsPreconnected T := by
    apply (convex_openSegment x y).isPreconnected.subset_closure
    · exact Set.subset_insert _ _
    · exact Set.insert_subset hxclosure subset_closure
  have hTavoid : Disjoint T D.boundary := by
    apply Set.disjoint_left.mpr
    intro z hz hzboundary
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact hxnot hzboundary
    · exact Set.disjoint_left.mp havoid hz' hzboundary
  have hdis : Disjoint D.openDisk D.closedDiskᶜ := by
    apply Set.disjoint_left.mpr
    intro z hzi hzo
    exact hzo (hopen_sub hzi)
  have hcover : T ⊆ D.openDisk ∪ D.closedDiskᶜ := by
    intro z hz
    by_cases hzclosed : z ∈ D.closedDisk
    · left
      by_contra hzopen
      have hzboundary : z ∈ D.boundary := by
        rw [D.boundary_eq_closed_sdiff_open]
        exact ⟨hzclosed, hzopen⟩
      exact Set.disjoint_left.mp hTavoid hz hzboundary
    · exact Or.inr hzclosed
  have hTinside : T ⊆ D.openDisk :=
    hTconn.subset_left_of_subset_union hD D.closedDisk_isClosed.isOpen_compl hdis hcover
      ⟨x, by simp [T], hx⟩
  have hOpenSegClosed : openSegment ℝ x y ⊆ D.closedDisk := by
    intro z hz
    exact hopen_sub (hTinside (Set.mem_insert_of_mem x hz))
  have hwhole : segment ℝ x y ⊆ D.closedDisk :=
    segment_subset_closure_openSegment.trans
      (closure_minimal hOpenSegClosed D.closedDisk_isClosed)
  refine ⟨hwhole, ?_⟩
  have hyclosed := hwhole (right_mem_segment ℝ x y)
  by_cases hy : y ∈ D.openDisk
  · exact Or.inl hy
  · right
    rw [D.boundary_eq_closed_sdiff_open]
    exact ⟨hyclosed, hy⟩

/-- The independent step-in-disk geometry, conditional only on the precise
open-image topology. This has no repair or infinite-cluster premise. -/
theorem lattice_inside_step_of_topology (C : EndpointLatticeCircle)
    (hopen : IsOpen C.disk.openDisk)
    (x y : Vertex) (h : latticeAdj x y)
    (hx : endpointVertexPoint x ∈ C.disk.openDisk) :
    endpointEdgeTrace (edgeOfAdjacent x y h) ⊆ C.disk.closedDisk ∧
      (endpointVertexPoint y ∈ C.disk.openDisk ∨ endpointVertexPoint y ∈ C.disk.boundary) := by
  have hxnot : endpointVertexPoint x ∉ C.disk.boundary := by
    rw [C.disk.boundary_eq_closed_sdiff_open]
    exact fun hb => hb.2 hx
  have havoid : Disjoint (openSegment ℝ (endpointVertexPoint x) (endpointVertexPoint y))
      C.disk.boundary := by
    apply Set.disjoint_left.mpr
    intro p hp hpboundary
    have hpseg := openSegment_subset_segment ℝ (endpointVertexPoint x) (endpointVertexPoint y) hp
    by_cases hy : endpointVertexPoint y ∈ C.disk.boundary
    · have hsymm : latticeAdj y x := by
        unfold latticeAdj at *
        simpa only [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, Int.natAbs_neg] using h
      have hpseg' : p ∈ segment ℝ (endpointVertexPoint y) (endpointVertexPoint x) := by
        simpa only [segment_symm] using hpseg
      have hpy : p = endpointVertexPoint y :=
        endpoint_lattice_circle_unique C y x hsymm hy hxnot p hpseg' hpboundary
      have hyin : endpointVertexPoint y ∈ openSegment ℝ (endpointVertexPoint x)
          (endpointVertexPoint y) := by simpa only [hpy] using hp
      have hxy : endpointVertexPoint x = endpointVertexPoint y :=
        (right_mem_openSegment_iff).mp hyin
      exact hxnot (by simpa only [hxy] using hy)
    · have hends := segment_circle_hit_endpoint C x y h p hpseg hpboundary
      exact hends.elim hxnot hy
  obtain ⟨hseg, hy⟩ := inside_segment_of_open_avoids_boundary C.disk hopen
    (endpointVertexPoint x) (endpointVertexPoint y) hx havoid
  refine ⟨?_, hy⟩
  intro p hp
  obtain ⟨a, b, he, hmem⟩ := hp
  change s(x, y) = s(a, b) at he
  apply hseg
  rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simpa only [ha, hb] using hmem
  · simpa only [ha, hb, segment_symm] using hmem

/-- The genuine shared inside-step instance consumed by all endpoint cases. -/
theorem lattice_inside_step (C : EndpointLatticeCircle) (x y : Vertex)
    (h : latticeAdj x y) (hx : endpointVertexPoint x ∈ C.disk.openDisk) :
    endpointEdgeTrace (edgeOfAdjacent x y h) ⊆ C.disk.closedDisk ∧
      (endpointVertexPoint y ∈ C.disk.openDisk ∨ endpointVertexPoint y ∈ C.disk.boundary) := by
  exact lattice_inside_step_of_topology C C.disk.openDisk_isOpen x y h hx

end Q23.Repair

#print axioms Q23.Repair.lattice_inside_step_of_topology
#print axioms Q23.Repair.lattice_inside_step
