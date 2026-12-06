import RepairCombingCutDecomposition

open Set
namespace Q23.Repair

/-- At a vertex outside a genuinely drawn Jordan disk, no incident local
edge enters its open interior. An endpoint on the boundary is allowed. -/
theorem EmbeddedJordanCycle.edgeImage_avoids_open_of_incident_outside
    {G : FiniteMultigraph} {d : LocalDrawing G} (B : EmbeddedJordanCycle d)
    (e : G.Edge) (he : e ∈ d.localEdges) {v : G.Vertex} (hv : G.IncidentAt e v)
    (hout : d.vertexPoint v ∉ B.disk.closedDisk) :
    d.edgeImage e ⊆ B.disk.openDiskᶜ := by
  have hne : e ∉ B.cycle.edgeSet := by
    intro h
    obtain ⟨i,hi⟩ := h
    have hInc := B.cycle.incidence i
    rw [hi] at hInc
    have hV : v ∈ B.cycle.vertexSet := by
      rcases hInc with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hv with hv|hv
      · exact ⟨i,h1.symm.trans hv⟩
      · exact ⟨_,h2.symm.trans hv⟩
      · exact ⟨_,h1.symm.trans hv⟩
      · exact ⟨i,h2.symm.trans hv⟩
    have hb := (B.mem_boundary_iff_vertex v).mpr hV
    rw [B.disk.boundary_eq_closed_sdiff_open] at hb
    exact hout hb.1
  have hv' : d.vertexPoint v ∈ range (d.edgeArc e he) := by
    rcases hv with hs|ht
    · exact ⟨intervalZero,(d.arc_start e he).trans (congrArg d.vertexPoint hs)⟩
    · exact ⟨intervalOne,(d.arc_end e he).trans (congrArg d.vertexPoint ht)⟩
  rcases B.edge_open_side e he hne with hs|hs
  · have hR := d.edge_range_subset_of_open_subset_closed e he B.disk.closedDisk_isClosed
      (hs.trans (combing_openDisk_subset_closedDisk B.disk))
    exact (hout (hR hv')).elim
  · have hR := d.edge_range_subset_of_open_subset_closed e he B.disk.openDisk_isOpen.isClosed_compl
      (hs.trans (fun _ h h' => h (combing_openDisk_subset_closedDisk B.disk h')))
    intro x hx
    obtain ⟨hl,hh⟩ := mem_iUnion.mp hx
    exact hR hh

/-- Keep precisely the genuinely drawn edges within a specified closed
annulus. The physical edge maps themselves do not change. -/
def LocalDrawing.restrictClosedAnnulus {G : FiniteMultigraph} (d : LocalDrawing G)
    (O I : JordanDisk) : LocalDrawing G where
  vertexPoint := d.vertexPoint
  vertex_injective := d.vertex_injective
  localEdges := {e | e ∈ d.localEdges ∧ d.edgeImage e ⊆ closedAnnulus O I}
  edgeArc := fun e he => d.edgeArc e he.1
  arc_continuous := fun e he => d.arc_continuous e he.1
  arc_start := fun e he => d.arc_start e he.1
  arc_end := fun e he => d.arc_end e he.1
  arc_simple := fun e he => d.arc_simple e he.1
  arc_avoids_vertices := fun e he => d.arc_avoids_vertices e he.1
  arcs_intersect_at_ends := fun e f he hf => d.arcs_intersect_at_ends e f he.1 hf.1

theorem LocalDrawing.restrictClosedAnnulus_edgeImage_eq {G : FiniteMultigraph}
    (d : LocalDrawing G) (O I : JordanDisk) (e : G.Edge)
    (he : e ∈ (d.restrictClosedAnnulus O I).localEdges) :
    (d.restrictClosedAnnulus O I).edgeImage e = d.edgeImage e := by
  ext x
  constructor
  · intro hx
    obtain ⟨h,ht⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨h.1,ht⟩
  · intro hx
    obtain ⟨h,ht⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨he,ht⟩

/-- Actual subannulus between two nested drawn rows, with full incidence
at interior graph vertices. The old exterior is not presumed planar. -/
def LocalAnnulusEmbedding.between_cycles {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) (O I : EmbeddedJordanCycle A.drawing)
    (hn : I.disk.closedDisk ⊆ O.disk.openDisk)
    (hO : O.disk.closedDisk ⊆ A.outer.closedDisk)
    (hI : A.inner.closedDisk ⊆ I.disk.closedDisk) : LocalAnnulusEmbedding G where
  outer := O.disk
  inner := I.disk
  inner_inside := hn
  drawing := A.drawing.restrictClosedAnnulus O.disk I.disk
  edges_in_annulus := by
    intro e he
    rw [A.drawing.restrictClosedAnnulus_edgeImage_eq _ _ e he]
    exact he.2
  interior_complete := by
    intro v hv e hi
    have hOut : A.drawing.vertexPoint v ∈ A.outer.openDisk := by
      rw [← A.outer.interior_closedDisk_eq_openDisk]
      apply interior_mono hO
      rw [O.disk.interior_closedDisk_eq_openDisk]
      exact hv.1
    have hIn : A.drawing.vertexPoint v ∉ A.inner.closedDisk := fun h => hv.2 (hI h)
    have hl := A.interior_complete v ⟨hOut,hIn⟩ e hi
    have ho := O.edgeImage_subset_closed_of_incident_inside e hl hi hv.1
    have hins := I.edgeImage_avoids_open_of_incident_outside e hl hi hv.2
    exact ⟨hl,fun p hp => ⟨ho hp,hins hp⟩⟩

theorem LocalDrawing.restrictClosedAnnulus_graphImage_eq {G : FiniteMultigraph}
    (d : LocalDrawing G) (O I : JordanDisk) (V : Set G.Vertex) (E : Set G.Edge)
    (h : E ⊆ (d.restrictClosedAnnulus O I).localEdges) :
    (d.restrictClosedAnnulus O I).graphImage V E = d.graphImage V E := by
  unfold LocalDrawing.graphImage
  apply congrArg (d.vertexPoint '' V ∪ ·)
  apply iUnion_congr
  intro e
  apply iUnion_congr
  intro he
  exact d.restrictClosedAnnulus_edgeImage_eq O I e (h he)

end Q23.Repair
#print axioms Q23.Repair.LocalAnnulusEmbedding.between_cycles
