import RepairNormalizationBoundarySides

open Set
namespace Q23.Repair

/-- The open part of a drawn edge has a convenient real-interval image
description, valid also for a graph loop. -/
private theorem openArc_image {G : FiniteMultigraph} (d : LocalDrawing G)
    (e : G.Edge) (he : e ∈ d.localEdges) :
    d.edgeArc e he '' {t : UnitInterval | t ≠ intervalZero ∧ t ≠ intervalOne} =
      (d.edgeArc e he ∘ Set.projIcc 0 1 (by norm_num)) '' Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t, ⟨h0,h1⟩, rfl⟩
    have h0' : (0 : ℝ) < t.val := lt_of_le_of_ne t.property.1 (fun h => h0 (Subtype.ext h.symm))
    have h1' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h))
    exact ⟨t.val, ⟨h0',h1'⟩, congrArg (d.edgeArc e he) (Set.projIcc_of_mem _ t.property)⟩
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    have heq := Set.projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) ht'
    refine ⟨⟨t,ht'⟩, ⟨?_,?_⟩, congrArg (d.edgeArc e he) heq.symm⟩
    · intro h
      exact ht.1.ne (congrArg Subtype.val h).symm
    · intro h
      exact ht.2.ne (congrArg Subtype.val h)

/-- If the open part of a drawn edge meets a drawn Jordan cycle, the
edge belongs to that cycle. No crossing between edge interiors is assumed. -/
theorem EmbeddedJordanCycle.edge_open_avoids_boundary {G : FiniteMultigraph}
    {d : LocalDrawing G} (J : EmbeddedJordanCycle d) (e : G.Edge)
    (he : e ∈ d.localEdges) (hnot : e ∉ J.cycle.edgeSet) :
    Disjoint (d.edgeArc e he '' {t : UnitInterval | t ≠ intervalZero ∧ t ≠ intervalOne})
      J.disk.boundary := by
  rw [← J.image_eq_boundary]
  apply Set.disjoint_left.mpr
  rintro x ⟨t, ⟨ht0,ht1⟩, rfl⟩ (⟨v, _, hv⟩ | h)
  · exact d.arc_avoids_vertices e he t ht0 ht1 v hv.symm
  · obtain ⟨f, hf⟩ := Set.mem_iUnion.mp h
    obtain ⟨hfC, hf⟩ := Set.mem_iUnion.mp hf
    obtain ⟨hl, u, hu⟩ := Set.mem_iUnion.mp hf
    have hne : e ≠ f := fun h => hnot (h.symm ▸ hfC)
    exact ((d.arcs_intersect_at_ends e f he hl hne t u hu.symm).1).elim ht0 ht1

/-- Adler's elementary edge classification behind a finite chord extraction:
the open part of a noncircle edge lies entirely inside or entirely outside. -/
theorem EmbeddedJordanCycle.edge_open_side {G : FiniteMultigraph}
    {d : LocalDrawing G} (J : EmbeddedJordanCycle d) (e : G.Edge)
    (he : e ∈ d.localEdges) (hnot : e ∉ J.cycle.edgeSet) :
    (d.edgeArc e he '' {t : UnitInterval | t ≠ intervalZero ∧ t ≠ intervalOne})
          ⊆ J.disk.openDisk ∨
      (d.edgeArc e he '' {t : UnitInterval | t ≠ intervalZero ∧ t ≠ intervalOne})
          ⊆ J.disk.closedDiskᶜ := by
  let A := d.edgeArc e he '' {t : UnitInterval | t ≠ intervalZero ∧ t ≠ intervalOne}
  have hconn : IsPreconnected A := by
    change IsPreconnected (d.edgeArc e he '' _)
    rw [openArc_image]
    exact isPreconnected_Ioo.image _ ((d.arc_continuous e he).comp continuous_projIcc).continuousOn
  have hdis := J.edge_open_avoids_boundary e he hnot
  by_cases hout : ∃ x ∈ A, x ∉ J.disk.closedDisk
  · exact Or.inr (J.disk.connected_avoids_boundary_outside A hconn hdis hout)
  · left
    intro x hx
    have hc : x ∈ J.disk.closedDisk := by
      by_contra! h
      exact hout ⟨x,hx,h⟩
    by_contra h
    apply Set.disjoint_left.mp hdis hx
    rw [J.disk.boundary_eq_closed_sdiff_open]
    exact ⟨hc,h⟩

/-- If all nonendpoint points of a drawn edge lie in a closed set,
its endpoints also lie there, by continuity up to both ends. -/
theorem LocalDrawing.edge_range_subset_of_open_subset_closed
    {G : FiniteMultigraph} (d : LocalDrawing G) (e : G.Edge) (he : e ∈ d.localEdges)
    {S : Set Plane} (hS : IsClosed S)
    (h : d.edgeArc e he '' {t : UnitInterval | t ≠ intervalZero ∧ t ≠ intervalOne} ⊆ S) :
    Set.range (d.edgeArc e he) ⊆ S := by
  let g := d.edgeArc e he ∘ Set.projIcc 0 1 (by norm_num)
  have hg : Continuous g := (d.arc_continuous e he).comp continuous_projIcc
  have hpre : Ioo (0 : ℝ) 1 ⊆ g ⁻¹' S := by
    intro x hx
    apply h
    rw [openArc_image]
    exact ⟨x,hx,rfl⟩
  have hfull := (hS.preimage hg).closure_subset_iff.mpr hpre
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hfull
  rintro _ ⟨t,rfl⟩
  have ht := hfull t.property
  change d.edgeArc e he (Set.projIcc _ _ _ t.val) ∈ S at ht
  rw [Set.projIcc_of_mem _ t.property] at ht
  exact ht

/-- Actual endpoint membership, including the as-drawn edge's orientation. -/
theorem LocalDrawing.incident_ends_in_edge_range {G : FiniteMultigraph}
    (d : LocalDrawing G) {e : G.Edge} (he : e ∈ d.localEdges) {u v : G.Vertex}
    (hi : G.Incident e u v) :
    d.vertexPoint u ∈ Set.range (d.edgeArc e he) ∧ d.vertexPoint v ∈ Set.range (d.edgeArc e he) := by
  rcases hi with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨intervalZero,(d.arc_start e he).trans (congrArg d.vertexPoint h₁)⟩,
      ⟨intervalOne,(d.arc_end e he).trans (congrArg d.vertexPoint h₂)⟩⟩
  · exact ⟨⟨intervalOne,(d.arc_end e he).trans (congrArg d.vertexPoint h₂)⟩,
      ⟨intervalZero,(d.arc_start e he).trans (congrArg d.vertexPoint h₁)⟩⟩

/-- This proposition concerns the full open arc, not just the endpoints.
It is the label used to extract an inner chord from consecutive graph edges. -/
def EmbeddedJordanCycle.InnerEdge {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) (e : G.Edge) : Prop :=
  ∃ he : e ∈ d.localEdges,
    d.edgeArc e he '' {t : UnitInterval | t ≠ intervalZero ∧ t ≠ intervalOne} ⊆ J.disk.openDisk

theorem EmbeddedJordanCycle.InnerEdge.ends_closed {G : FiniteMultigraph} {d : LocalDrawing G}
    {J : EmbeddedJordanCycle d} {e : G.Edge} {u v : G.Vertex}
    (h : J.InnerEdge e) (hi : G.Incident e u v) :
    d.vertexPoint u ∈ J.disk.closedDisk ∧ d.vertexPoint v ∈ J.disk.closedDisk := by
  obtain ⟨he,h⟩ := h
  have hs := d.edge_range_subset_of_open_subset_closed e he J.disk.closedDisk_isClosed
    (h.trans (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩))
  exact ⟨hs (d.incident_ends_in_edge_range he hi).1, hs (d.incident_ends_in_edge_range he hi).2⟩

/-- Every drawn edge incident to a strictly inner vertex is an inner edge.
It cannot be a circle edge, nor can its open arc lie outside. -/
theorem EmbeddedJordanCycle.innerEdge_of_incident_inner {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) {e : G.Edge} {u v : G.Vertex}
    (he : e ∈ d.localEdges) (hi : G.Incident e u v)
    (hu : d.vertexPoint u ∈ J.disk.openDisk) : J.InnerEdge e := by
  have hn : e ∉ J.cycle.edgeSet := by
    intro hh
    have hb : d.vertexPoint u ∈ J.disk.boundary := by
      rw [← J.image_eq_boundary]
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hh,mem_iUnion.mpr
        ⟨he,(d.incident_ends_in_edge_range he hi).1⟩⟩⟩)
    rw [J.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 hu
  rcases J.edge_open_side e he hn with hin | hout
  · exact ⟨he,hin⟩
  · have hc : IsClosed J.disk.openDiskᶜ := J.disk.openDisk_isOpen.isClosed_compl
    have hs := d.edge_range_subset_of_open_subset_closed e he hc
      (hout.trans (by
        intro _ hx
        exact fun ⟨x,_,h⟩ => hx ⟨x,h⟩))
    exact False.elim (hs (d.incident_ends_in_edge_range he hi).1 hu)

#print axioms EmbeddedJordanCycle.edge_open_avoids_boundary
#print axioms EmbeddedJordanCycle.edge_open_side
#print axioms EmbeddedJordanCycle.InnerEdge.ends_closed
#print axioms EmbeddedJordanCycle.innerEdge_of_incident_inner
end Q23.Repair
