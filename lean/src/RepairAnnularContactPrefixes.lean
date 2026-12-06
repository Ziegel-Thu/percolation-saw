import RepairAnnularQuartetCrossing

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph} {n : ℕ} {D : LocalAnnulusEmbedding G}
variable {R : WeakRailedAnnulus D (2*n+2) (2*n+2)} (H : AnnularPointContact R)

private theorem graphImage_mono_annular (d : LocalDrawing G)
    {V W : Set G.Vertex} {E F : Set G.Edge} (hV : V ⊆ W) (hE : E ⊆ F) :
    d.graphImage V E ⊆ d.graphImage W F := by
  rintro z (⟨v,hv,rfl⟩ | hz)
  · exact Or.inl ⟨v,hV hv,rfl⟩
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hef,hz⟩ := Set.mem_iUnion.mp he
    exact Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hE hef,hz⟩⟩)

private theorem path_start_mem_annular (P : GraphPath G) : P.start ∈ P.vertexSet := ⟨0,rfl⟩
private theorem path_finish_mem_annular (P : GraphPath G) : P.finish ∈ P.vertexSet :=
  ⟨Fin.last _,rfl⟩

/-- The physical segment from the outer endpoint to the actual contact of
a specified nested row, with the exact clipped support available. -/
noncomputable def AnnularPointContact.prefix (_H : AnnularPointContact R) (r t : Fin (2*n+2)) :
    AnnularRailInterval (R.rail t) 0 (R.pointPositions t r) :=
  Classical.choice (AnnularRailInterval.exists_of_le (by simp))

theorem AnnularPointContact.prefix_image_subset (r t : Fin (2*n+2)) :
    D.drawing.pathImage (H.prefix r t).path ⊆ D.drawing.pathImage (R.rail t) :=
  graphImage_mono_annular _ (H.prefix r t).vertex_subset (H.prefix r t).edge_subset

theorem AnnularPointContact.prefix_vertex_inner (r t : Fin (2*n+2)) :
    (H.prefix r t).path.vertexSet ∩ (R.circle r).cycle.vertexSet =
      {(H.prefix r t).path.finish} := by
  ext v
  constructor
  · rintro ⟨hvP,hvC⟩
    have he : v ∈ (H.toPointGrid.row r).vertexSet ∩ (H.toPointGrid.rail t).vertexSet :=
      ⟨hvC,(H.prefix r t).vertex_subset hvP⟩
    rw [H.toPointGrid.contact_exact r t] at he
    exact Set.mem_singleton_iff.mpr ((Set.mem_singleton_iff.mp he).trans (H.prefix r t).finishes.symm)
  · intro hv
    rw [Set.mem_singleton_iff.mp hv]
    exact ⟨path_finish_mem_annular _,(H.prefix r t).finishes.symm ▸ R.pointPositions_mem r t⟩

theorem AnnularPointContact.prefix_drawn_inner (r t : Fin (2*n+2)) :
    D.drawing.pathImage (H.prefix r t).path ∩ (R.circle r).disk.boundary =
      {D.drawing.vertexPoint (H.prefix r t).path.finish} := by
  rw [←(R.circle r).image_eq_boundary]
  refine Subset.antisymm ?_ ?_
  · intro z hz
    apply Set.mem_singleton_iff.mpr
    apply H.unique r t
    · exact ⟨hz.2,H.prefix_image_subset r t hz.1⟩
    · apply And.intro
      · exact Or.inl ⟨_,(H.prefix r t).finishes.symm ▸ R.pointPositions_mem r t,rfl⟩
      · exact H.prefix_image_subset r t (Or.inl ⟨_,path_finish_mem_annular _,rfl⟩)
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨Or.inl ⟨_,path_finish_mem_annular _,rfl⟩,
      Or.inl ⟨_,(H.prefix r t).finishes.symm ▸ R.pointPositions_mem r t,rfl⟩⟩

theorem AnnularPointContact.prefix_outer (r t : Fin (2*n+2)) :
    D.drawing.pathImage (H.prefix r t).path ∩ D.outer.boundary =
      {D.drawing.vertexPoint (H.prefix r t).path.start} := by
  have hb : (R.circle 0).disk.boundary = D.outer.boundary := by
    have he := R.outer_boundary 0 rfl
    rw [(R.circle 0).disk.boundary_eq_frontier,D.outer.boundary_eq_frontier,
      ← (R.circle 0).disk.interior_closedDisk_eq_openDisk,
      ← D.outer.interior_closedDisk_eq_openDisk,he]
  rw [← hb,← (R.circle 0).image_eq_boundary]
  have hs : D.drawing.vertexPoint (H.prefix r t).path.start ∈
      D.drawing.cycleImage (R.circle 0).cycle := by
    rw [(R.circle 0).image_eq_boundary,hb,(H.prefix r t).starts]
    exact R.start_on_outer t
  have ht : D.drawing.vertexPoint (H.prefix r t).path.start ∈ D.drawing.pathImage (H.prefix r t).path :=
    Or.inl ⟨_,path_start_mem_annular _,rfl⟩
  refine Subset.antisymm ?_ ?_
  · intro z hz
    exact Set.mem_singleton_iff.mpr (H.unique 0 t ⟨hz.2,H.prefix_image_subset r t hz.1⟩
      ⟨hs,H.prefix_image_subset r t ht⟩)
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨ht,hs⟩

theorem AnnularPointContact.prefix_in_outer (r t : Fin (2*n+2)) :
    D.drawing.pathImage (H.prefix r t).path ⊆ D.outer.closedDisk :=
  (H.prefix_image_subset r t).trans ((R.rail_in_annulus t).trans sdiff_subset)

theorem AnnularPointContact.prefixes_disjoint (r t u : Fin (2*n+2)) (h : t ≠ u) :
    Disjoint (H.prefix r t).path.vertexSet (H.prefix r u).path.vertexSet :=
  (R.rails_disjoint t u h).mono (H.prefix r t).vertex_subset (H.prefix r u).vertex_subset

private theorem graphImage_union_annular (d : LocalDrawing G)
    (V W : Set G.Vertex) (E F : Set G.Edge) :
    d.graphImage (V ∪ W) (E ∪ F) = d.graphImage V E ∪ d.graphImage W F := by
  ext z
  simp only [LocalDrawing.graphImage,mem_union,mem_image,mem_iUnion]
  aesop

/-- The two actual rail prefixes, joined at their unique contacts by
an actual path on a strictly nested row, give a genuine outer crosscut. -/
theorem AnnularPointContact.prefix_crosscut (r t u : Fin (2*n+2)) (hr : 0 < r.val)
    (htu : t ≠ u) (c : GraphPath G)
    (hcv : c.vertexSet ⊆ (R.circle r).cycle.vertexSet)
    (hce : c.edgeSet ⊆ (R.circle r).cycle.edgeSet)
    (hcs : c.start = (H.prefix r t).path.finish)
    (hct : c.finish = (H.prefix r u).path.finish) :
    ∃ p : GraphPath G, p.start = (R.rail t).start ∧ p.finish = (R.rail u).start ∧
      p.edgeSet = (H.prefix r t).path.edgeSet ∪ c.edgeSet ∪ (H.prefix r u).path.edgeSet ∧
      p.vertexSet = (H.prefix r t).path.vertexSet ∪ c.vertexSet ∪ (H.prefix r u).path.vertexSet ∧
      D.drawing.pathImage p = D.drawing.pathImage (H.prefix r t).path ∪
        D.drawing.pathImage c ∪ D.drawing.pathImage (H.prefix r u).path ∧
      0 < p.length ∧ p.edgeSet ⊆ D.drawing.localEdges ∧
      D.drawing.pathImage p ⊆ D.outer.closedDisk ∧
      D.drawing.pathInterior p ⊆ D.outer.openDisk := by
  let a := (H.prefix r t).path
  let b := (H.prefix r u).path
  have ha : a.vertexSet ∩ c.vertexSet = {a.finish} := by
    refine Subset.antisymm ?_ ?_
    · rw [← H.prefix_vertex_inner r t]
      exact fun _ h => ⟨h.1,hcv h.2⟩
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz, ← hcs]
      exact ⟨hcs.symm ▸ path_finish_mem_annular _,path_start_mem_annular _⟩
  have hb : c.vertexSet ∩ b.vertexSet = {b.finish} := by
    refine Subset.antisymm ?_ ?_
    · rw [← H.prefix_vertex_inner r u]
      exact fun _ h => ⟨h.2,hcv h.1⟩
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz, ← hct]
      exact ⟨path_finish_mem_annular _,hct.symm ▸ path_finish_mem_annular _⟩
  obtain ⟨p,hpl,hps,hpt,hpv,hpe⟩ :=
    annular_rail_arc_rail hcs.symm hct ha hb (H.prefixes_disjoint r t u htu)
  have hpimg : D.drawing.pathImage p = D.drawing.pathImage a ∪
      D.drawing.pathImage c ∪ D.drawing.pathImage b := by
    unfold LocalDrawing.pathImage
    rw [hpv,hpe,graphImage_union_annular,graphImage_union_annular]
  have hsep : (R.circle r).disk.closedDisk ⊆ D.outer.openDisk := by
    have hh := R.nested (0 : Fin (2*n+2)) r hr
    rw [← (R.circle 0).disk.interior_closedDisk_eq_openDisk,R.outer_boundary 0 rfl,
      D.outer.interior_closedDisk_eq_openDisk] at hh
    exact hh
  have hci : D.drawing.pathImage c ⊆ D.outer.openDisk := by
    refine (graphImage_mono_annular D.drawing hcv hce).trans ?_
    change D.drawing.cycleImage (R.circle r).cycle ⊆ D.outer.openDisk
    rw [(R.circle r).image_eq_boundary,(R.circle r).disk.boundary_eq_closed_sdiff_open]
    exact sdiff_subset.trans hsep
  have hcc : D.outer.openDisk ⊆ D.outer.closedDisk := by
    rw [← D.outer.interior_closedDisk_eq_openDisk]
    exact interior_subset
  have hpc : D.drawing.pathImage p ⊆ D.outer.closedDisk := by
    rw [hpimg]
    exact union_subset (union_subset (H.prefix_in_outer r t) (hci.trans hcc))
      (H.prefix_in_outer r u)
  refine ⟨p,hps.trans (H.prefix r t).starts,hpt.trans (H.prefix r u).starts,
    hpe,hpv,hpimg,?_,?_,hpc,?_⟩
  · by_contra! hn
    have he : p.start = p.finish := by
      apply congrArg p.vertex
      apply Fin.ext
      exact (Nat.eq_zero_of_le_zero hn).symm
    exact Set.disjoint_left.mp (H.prefixes_disjoint r t u htu) (path_start_mem_annular a)
      ((hps.symm.trans (he.trans hpt)) ▸ path_start_mem_annular b)
  · rw [hpe]
    exact union_subset (union_subset ((H.prefix r t).edge_subset.trans (R.rail_edges_local t))
      (hce.trans (R.circle r).edges_local)) ((H.prefix r u).edge_subset.trans (R.rail_edges_local u))
  · intro z hz
    by_contra hh
    have hb' : z ∈ D.outer.boundary := by
      rw [D.outer.boundary_eq_closed_sdiff_open]
      exact ⟨hpc hz.1,hh⟩
    have hu' := hz.1
    rw [hpimg] at hu'
    rcases hu' with (h | h) | h
    · have he : z ∈ ({D.drawing.vertexPoint a.start} : Set Plane) := by rw [← H.prefix_outer r t]; exact ⟨h,hb'⟩
      exact hz.2 (Or.inl ((Set.mem_singleton_iff.mp he).trans (congrArg D.drawing.vertexPoint hps.symm)))
    · exact hh (hci h)
    · have he : z ∈ ({D.drawing.vertexPoint b.start} : Set Plane) := by rw [← H.prefix_outer r u]; exact ⟨h,hb'⟩
      exact hz.2 (Or.inr ((Set.mem_singleton_iff.mp he).trans (congrArg D.drawing.vertexPoint hpt.symm)))

#print axioms AnnularPointContact.prefix_crosscut
#print axioms AnnularPointContact.prefix
#print axioms AnnularPointContact.prefix_vertex_inner
#print axioms AnnularPointContact.prefix_drawn_inner
#print axioms AnnularPointContact.prefix_outer
#print axioms AnnularPointContact.prefix_in_outer
#print axioms AnnularPointContact.prefixes_disjoint
end Q23.Repair
