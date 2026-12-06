import RepairDryWellCaps
import RepairCrosscutStripSide
import RepairDryWellWitnessRows

open Set
namespace Q23.Repair

/-- Two finished high rows bound an actual side strip, a Jordan disk with
literal open interior inside the annulus and the ordinary side. This is
the domain in which the column matching and lateral transport live. -/
theorem DryWell.side_strip_is_disk {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount)
    (a b : Fin w) (ha : (W.level i).val < a.val) (hab : a.val < b.val) :
    ∃ R : JordanDisk,
      R.closedDisk =
        (((W.cycles.circle b).disk.closedDisk \ (W.cycles.circle a).disk.closedDisk) ∩
          W.ordinarySide i) ∪ ((W.cycles.circle a).disk.boundary ∩ W.ordinarySide i) ∧
      R.openDisk =
        openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
          interior (W.ordinarySide i) := by
  let K := (W.cycles.circle a).disk
  let J := (W.cycles.circle b).disk
  let B := W.ordinarySide i
  let P := D.drawing.pathImage (W.leg i)
  let Rw := K.boundary ∩ B
  obtain ⟨Ac,hAc,hAcB⟩ := W.circle_high_cap i a ha
  obtain ⟨Bc,hBc,hBcB⟩ := W.circle_high_cap i b (ha.trans hab)
  change Ac.closedDisk = K.closedDisk ∩ B at hAc
  change Bc.closedDisk = J.closedDisk ∩ B at hBc
  change Ac.boundary = Rw ∪ (K.closedDisk ∩ P) at hAcB
  change Bc.boundary = (J.boundary ∩ B) ∪ (J.closedDisk ∩ P) at hBcB
  have KJ : K.closedDisk ⊆ J.openDisk := W.cycles.nesting a b hab
  have open_in_closed (B : JordanDisk) : B.openDisk ⊆ B.closedDisk := by
    rintro _ ⟨t,_,rfl⟩
    exact ⟨t,rfl⟩
  have boundary_closed (B : JordanDisk) : B.boundary ⊆ B.closedDisk := by
    rw [B.boundary_eq_closed_sdiff_open]
    exact sdiff_subset
  have haSub : Ac.closedDisk ⊆ Bc.closedDisk := by
    rw [hAc,hBc]
    exact inter_subset_inter_left _ (KJ.trans (open_in_closed J))
  have hRw : Rw ⊆ Ac.boundary := by rw [hAcB]; exact subset_union_left
  have HH : Ac.boundary ⊆ Bc.boundary ∪ Rw := by
    rw [hAcB,hBcB]
    rintro x (h|⟨hk,hp⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨open_in_closed J (KJ hk),hp⟩)
  have hBi : Bc.openDisk = J.openDisk ∩ interior B := by
    rw [← Bc.interior_closedDisk_eq_openDisk,hBc,interior_inter,J.interior_closedDisk_eq_openDisk]
  obtain ⟨v,w,_,hvw,p,_,hp,_,hends,hpe,_,_,hrow⟩ := W.circle_row_of_above_level i a ha
  change Rw = D.drawing.pathImage p at hrow
  have hpL : p.edgeSet ⊆ D.drawing.localEdges := fun _ he => (W.cycles.circle a).edges_local (hpe ▸ Or.inl he)
  have hPcut : P ∩ K.boundary = {D.drawing.vertexPoint v,D.drawing.vertexPoint w} := by
    have heD : Disjoint (W.leg i).edgeSet (W.cycles.circle a).cycle.edgeSet :=
      (W.circle_edges_unused a).symm.mono_left (W.leg_edges_in_spanning i)
    change D.drawing.pathImage (W.leg i) ∩ (W.cycles.circle a).disk.boundary = _
    rw [← (W.cycles.circle a).image_eq_boundary,
      drawing_path_cycle_inter_of_edge_disjoint D.drawing _ _ heD]
    change D.drawing.vertexPoint '' pathCycleVertices (W.leg i) (W.cycles.circle a).cycle = _
    rw [hvw,image_insert_eq,image_singleton]
  have hpair :
      ({D.drawing.vertexPoint p.start,D.drawing.vertexPoint p.finish} : Set Plane) =
        {D.drawing.vertexPoint v,D.drawing.vertexPoint w} := by
    rcases hends with h|h <;> simp [h.1,h.2.1,Set.pair_comm]
  have pEnd (x : Plane)
      (h : x ∈ ({D.drawing.vertexPoint p.start,D.drawing.vertexPoint p.finish} : Set Plane)) :
      x ∈ Bc.boundary := by
    rw [hpair,← hPcut] at h
    rw [hBcB]
    exact Or.inr ⟨open_in_closed J (KJ (boundary_closed K h.2)),h.1⟩
  have hinside : D.drawing.pathInterior p ⊆ Bc.openDisk := by
    intro x hx
    have H : x ∈ K.boundary ∩ B := by
      change x ∈ Rw
      rw [hrow]
      exact hx.1
    rw [hBi]
    refine ⟨KJ (boundary_closed K H.1),?_⟩
    have hDin : x ∈ D.disk.openDisk := W.cycles_strictly_inside a (boundary_closed K H.1)
    exact W.interior_of_side_point_off_leg i hDin H.2
      (fun he => hx.2 (hpair.symm ▸ (hPcut ▸ ⟨he,H.1⟩)))
  obtain ⟨Sides⟩ := D.drawing.exists_drawn_closedCrosscutSides Bc p hp hpL
    (pEnd _ (Or.inl rfl)) (pEnd _ (Or.inr rfl)) hinside
  obtain ⟨E,hE,hEo⟩ := Sides.other_side_of_cap haSub
    (show D.drawing.pathImage p ⊆ Ac.boundary from hrow ▸ hRw)
    (show Ac.boundary ⊆ Bc.boundary ∪ D.drawing.pathImage p from hrow ▸ HH)
  refine ⟨E,?_,?_⟩
  · rw [hE,hAc,hBc,← hrow]
    ext x
    constructor
    · rintro (⟨⟨hJ,hB⟩,hn⟩ | hr)
      · exact Or.inl ⟨⟨hJ,fun hK => hn ⟨hK,hB⟩⟩,hB⟩
      · exact Or.inr hr
    · rintro (⟨⟨hJ,hK⟩,hB⟩ | hr)
      · exact Or.inl ⟨⟨hJ,hB⟩,fun h => hK h.1⟩
      · exact Or.inr hr
  · rw [hEo,hBi,hAc]
    change ((J.openDisk ∩ interior B) \ (K.closedDisk ∩ B)) =
      (J.openDisk \ K.closedDisk) ∩ interior B
    ext x
    constructor
    · rintro ⟨⟨hJ,hB⟩,hn⟩
      exact ⟨⟨hJ,fun hK => hn ⟨hK,interior_subset hB⟩⟩,hB⟩
    · rintro ⟨⟨hJ,hK⟩,hB⟩
      exact ⟨⟨hJ,hB⟩,fun h => hK h.1⟩

/-- Exact boundary of the side strip: both ordinary circle rows and
exactly the two annular pieces of the original delimiting leg. -/
theorem DryWell.side_strip_boundary_exact {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount)
    (a b : Fin w) (ha : (W.level i).val < a.val) (hab : a.val < b.val) :
    ∃ R : JordanDisk,
      R.openDisk =
        openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
          interior (W.ordinarySide i) ∧
      R.boundary =
        (((W.cycles.circle b).disk.boundary ∩ W.ordinarySide i) ∪
          ((W.cycles.circle a).disk.boundary ∩ W.ordinarySide i)) ∪
        (closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
          D.drawing.pathImage (W.leg i)) := by
  let K := (W.cycles.circle a).disk
  let J := (W.cycles.circle b).disk
  let B := W.ordinarySide i
  let P := D.drawing.pathImage (W.leg i)
  obtain ⟨R,hR,hRo⟩ := W.side_strip_is_disk i a b ha hab
  change R.closedDisk = ((J.closedDisk \ K.closedDisk) ∩ B) ∪ (K.boundary ∩ B) at hR
  change R.openDisk = (J.openDisk \ K.closedDisk) ∩ interior B at hRo
  obtain ⟨Z,_,arc,hZ,hZB,hArc,_,_⟩ := W.ordinarySide_eq_crosscut_disk i
  change B = Z.closedDisk at hZ
  change Z.boundary = arc ∪ P at hZB
  refine ⟨R,hRo,?_⟩
  change R.boundary = ((J.boundary ∩ B) ∪ (K.boundary ∩ B)) ∪ ((J.closedDisk \ K.openDisk) ∩ P)
  rw [R.boundary_eq_closed_sdiff_open,hR,hRo]
  have ocl (V : JordanDisk) : V.openDisk ⊆ V.closedDisk := by
    rintro _ ⟨t,_,rfl⟩
    exact ⟨t,rfl⟩
  have bcl (V : JordanDisk) : V.boundary ⊆ V.closedDisk := by
    rw [V.boundary_eq_closed_sdiff_open]
    exact sdiff_subset
  have hjk : K.closedDisk ⊆ J.openDisk := W.cycles.nesting a b hab
  ext x
  constructor
  · rintro ⟨(⟨⟨hJ,hK⟩,hB⟩|h),hnot⟩
    · by_cases hJO : x ∈ J.openDisk
      · have hBi : x ∉ interior B := fun h => hnot ⟨⟨hJO,hK⟩,h⟩
        have hZb : x ∈ Z.boundary := by
          rw [Z.boundary_eq_closed_sdiff_open,← Z.interior_closedDisk_eq_openDisk,← hZ]
          exact ⟨hB,hBi⟩
        rw [hZB] at hZb
        have hD : x ∈ D.disk.openDisk := W.cycles_strictly_inside b hJ
        have hDb : x ∉ D.disk.boundary := by
          rw [D.disk.boundary_eq_closed_sdiff_open]; exact fun h => h.2 hD
        exact Or.inr ⟨⟨hJ,fun h => hK (ocl _ h)⟩,hZb.resolve_left (fun h => hDb (hArc h))⟩
      · have hJB : x ∈ J.boundary := by rw [J.boundary_eq_closed_sdiff_open]; exact ⟨hJ,hJO⟩
        exact Or.inl (Or.inl ⟨hJB,hB⟩)
    · exact Or.inl (Or.inr h)
  · rintro ((⟨hJ,hB⟩|⟨hK,hB⟩)|⟨⟨hJ,hK⟩,hP⟩)
    · have h := hJ
      rw [J.boundary_eq_closed_sdiff_open] at h
      exact ⟨Or.inl ⟨⟨h.1,fun hk => h.2 (hjk hk)⟩,hB⟩,fun h' => h.2 h'.1.1⟩
    · exact ⟨Or.inr ⟨hK,hB⟩,fun h' => h'.1.2 (bcl _ hK)⟩
    · have hZb : x ∈ Z.boundary := hZB.symm ▸ Or.inr hP
      have hB : x ∈ B := hZ.symm ▸ bcl Z hZb
      have hno : x ∉ interior B := by
        rw [hZ,Z.interior_closedDisk_eq_openDisk]
        rw [Z.boundary_eq_closed_sdiff_open] at hZb
        exact hZb.2
      refine ⟨?_,fun h => hno h.2⟩
      by_cases h : x ∈ K.closedDisk
      · have hk : x ∈ K.boundary := by rw [K.boundary_eq_closed_sdiff_open]; exact ⟨h,hK⟩
        exact Or.inr ⟨hk,hB⟩
      · exact Or.inl ⟨⟨hJ,h⟩,hB⟩

#print axioms DryWell.side_strip_boundary_exact
#print axioms DryWell.side_strip_is_disk
end Q23.Repair
