import RepairSchoenfliesDrySide
import RepairDryWellArmOrder
import RepairTightenChord
import RepairDrawingPathInclusion

open Set
namespace Q23.Repair

private theorem boundary_subset_closed_row (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
  rw [D.boundary_eq_closed_sdiff_open]
  exact sdiff_subset

/-- A genuine circle traversed by the separator cannot have both
of its complementary arcs on the same side of that separator.
The two endpoints may belong to both closed sides. -/
theorem ClosedDiskCrosscutSides.opposite_arcs_of_traversed_disk
    {D K : JordanDisk} {P U V E : Set Plane}
    (S : ClosedDiskCrosscutSides D P)
    (hk : K.closedDisk ⊆ D.openDisk)
    (hcover : K.boundary = (U ∪ V) ∪ E)
    (he : E ⊆ P)
    (hu : IsPreconnected U) (hv : IsPreconnected V)
    (huP : Disjoint U P) (hvP : Disjoint V P)
    (hvisit : (P ∩ K.openDisk).Nonempty) :
    (U ⊆ S.first.openDisk ∧ V ⊆ S.second.openDisk) ∨
      (U ⊆ S.second.openDisk ∧ V ⊆ S.first.openDisk) := by
  have hdisks : U ∪ V ⊆ D.openDisk := fun _ h =>
    hk (boundary_subset_closed_row K (hcover.symm ▸ Or.inl h))
  have hU : U ⊆ S.first.openDisk ∪ S.second.openDisk := by
    rw [← S.open_union]
    exact fun _ h => ⟨hdisks (Or.inl h),disjoint_left.mp huP h⟩
  have hV : V ⊆ S.first.openDisk ∪ S.second.openDisk := by
    rw [← S.open_union]
    exact fun _ h => ⟨hdisks (Or.inr h),disjoint_left.mp hvP h⟩
  have cant (A : JordanDisk) (hA : P ⊆ A.boundary)
      (hU' : U ⊆ A.openDisk) (hV' : V ⊆ A.openDisk) : False := by
    have hop : A.openDisk ⊆ A.closedDisk := by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨x,rfl⟩
    have hK : K.closedDisk ⊆ A.closedDisk :=
      K.closedDisk_subset_of_boundary_subset A (hcover ▸ union_subset
        (union_subset (hU'.trans hop) (hV'.trans hop))
        (he.trans (hA.trans (boundary_subset_closed_row A))))
    have hok : K.openDisk ⊆ A.openDisk := by
      rw [← K.interior_closedDisk_eq_openDisk,← A.interior_closedDisk_eq_openDisk]
      exact interior_mono hK
    obtain ⟨x,hxp,hxK⟩ := hvisit
    have hx := hA hxp
    rw [A.boundary_eq_closed_sdiff_open] at hx
    exact hx.2 (hok hxK)
  rcases hu.subset_or_subset S.first.openDisk_isOpen S.second.openDisk_isOpen S.open_disjoint hU with h₁|h₁ <;>
    rcases hv.subset_or_subset S.first.openDisk_isOpen S.second.openDisk_isOpen S.open_disjoint hV with h₂|h₂
  · exact (cant S.first (S.first_boundary ▸ subset_union_right) h₁ h₂).elim
  · exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₁,h₂⟩
  · exact (cant S.second (S.second_boundary ▸ subset_union_right) h₁ h₂).elim

/-- For a drawn positive path, removing its two endpoint images is precisely
the connected open parameter arc. -/
theorem LocalDrawing.pathInterior_preconnected {G : FiniteMultigraph} (d : LocalDrawing G)
    (p : GraphPath G) (hp : 0 < p.length) (hl : p.edgeSet ⊆ d.localEdges) :
    IsPreconnected (d.pathInterior p) := by
  obtain ⟨f,hf,hr⟩ := d.drawn_path_arc p hp hl
  have he : d.pathInterior p = f '' Ioo (0 : UnitInterval) 1 := by
    unfold LocalDrawing.pathInterior
    rw [← hr]
    ext x
    simp only [mem_sdiff,mem_range,mem_insert_iff,mem_singleton_iff,mem_image,mem_Ioo]
    constructor
    · rintro ⟨⟨t,rfl⟩,hn⟩
      refine ⟨t,⟨lt_of_le_of_ne (show (0 : UnitInterval) ≤ t from t.property.1) ?_,
        lt_of_le_of_ne (show t ≤ (1 : UnitInterval) from t.property.2) ?_⟩,rfl⟩
      · exact fun h => hn (Or.inl ((congrArg (fun t : UnitInterval => f t) h.symm).trans f.source))
      · exact fun h => hn (Or.inr ((congrArg (fun t : UnitInterval => f t) h).trans f.target))
    · rintro ⟨t,⟨ht₀,ht₁⟩,rfl⟩
      exact ⟨⟨t,rfl⟩,fun h => h.elim
        (fun he => (ne_of_gt ht₀) (hf (he.trans f.source.symm)))
        (fun he => (ne_of_lt ht₁) (hf (he.trans f.target.symm)))⟩
  rw [he]
  exact isPreconnected_Ioo.image _ f.continuous.continuousOn

/-- Actual union of both original drawn circle paths, including all edges
and all physical vertices. -/
private theorem row_path_union {G : FiniteMultigraph} (d : LocalDrawing G)
    (p q : GraphPath G) (c : GraphCycle G)
    (hv : p.vertexSet ∪ q.vertexSet = c.vertexSet) (he : p.edgeSet ∪ q.edgeSet = c.edgeSet) :
    d.pathImage p ∪ d.pathImage q = d.cycleImage c := by
  ext z
  change (z ∈ d.graphImage p.vertexSet p.edgeSet ∨ z ∈ d.graphImage q.vertexSet q.edgeSet) ↔
    z ∈ d.graphImage c.vertexSet c.edgeSet
  rw [← hv,← he]
  simp only [LocalDrawing.graphImage,mem_union,mem_image,mem_iUnion]
  constructor
  · rintro ((⟨v,hv,rfl⟩ | ⟨e,he,hz⟩) | (⟨v,hv,rfl⟩ | ⟨e,he,hz⟩))
    · exact Or.inl ⟨v,Or.inl hv,rfl⟩
    · exact Or.inr ⟨e,⟨Or.inl he,hz⟩⟩
    · exact Or.inl ⟨v,Or.inr hv,rfl⟩
    · exact Or.inr ⟨e,⟨Or.inr he,hz⟩⟩
  · rintro (⟨v,hv | hv,hz⟩ | ⟨e,⟨he | he,hz⟩⟩)
    · exact Or.inl (Or.inl ⟨v,hv,hz⟩)
    · exact Or.inr (Or.inl ⟨v,hv,hz⟩)
    · exact Or.inl (Or.inr ⟨e,he,hz⟩)
    · exact Or.inr (Or.inr ⟨e,he,hz⟩)

/-- At each strictly higher circle, a dry-well leg cuts the actual
circle into one row on its ordinary side and one row on the opposite side.
The row is a positive graph path of original circle edges, not just an arc. -/
theorem DryWell.circle_row_of_above_level {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i : Fin W.legCount) (k : Fin w) (hk : (W.level i).val < k.val) :
    ∃ a b : G.Vertex, a ≠ b ∧ pathCycleVertices (W.leg i) (W.cycles.circle k).cycle = {a,b} ∧
      ∃ p q : GraphPath G, 0 < p.length ∧ 0 < q.length ∧
        ((p.start = a ∧ p.finish = b ∧ q.start = b ∧ q.finish = a) ∨
          (p.start = b ∧ p.finish = a ∧ q.start = a ∧ q.finish = b)) ∧
        p.edgeSet ∪ q.edgeSet = (W.cycles.circle k).cycle.edgeSet ∧
        Disjoint p.edgeSet q.edgeSet ∧
        p.vertexSet ∪ q.vertexSet = (W.cycles.circle k).cycle.vertexSet ∧
        (W.cycles.circle k).disk.boundary ∩ W.ordinarySide i = D.drawing.pathImage p := by
  let d := D.drawing
  let J := W.cycles.circle k
  let R := d.pathImage (W.leg i)
  obtain ⟨a,b,hab,hcontact⟩ := Set.ncard_eq_two.mp (W.outer_contacts i k hk)
  have hac : a ∈ pathCycleVertices (W.leg i) J.cycle := hcontact.symm ▸ Or.inl rfl
  have hbc : b ∈ pathCycleVertices (W.leg i) J.cycle := hcontact.symm ▸ Or.inr rfl
  obtain ⟨a',ha'⟩ := hac.2
  obtain ⟨b',hb'⟩ := hbc.2
  have hab' : a' ≠ b' := fun h => hab (ha'.symm.trans ((congrArg J.cycle.vertex h).trans hb'))
  obtain ⟨p,q,hp,hq,hps,hpf,hqs,hqf,hee,hed,hv,_⟩ := graphCycle_arc_partition J.cycle a' b' hab'
  have hps' := hps.trans ha'
  have hpf' := hpf.trans hb'
  have hqs' := hqs.trans hb'
  have hqf' := hqf.trans ha'
  have hpl : p.edgeSet ⊆ d.localEdges := fun _ h => J.edges_local (hee ▸ Or.inl h)
  have hql : q.edgeSet ⊆ d.localEdges := fun _ h => J.edges_local (hee ▸ Or.inr h)
  have huj : d.pathImage p ∪ d.pathImage q = J.disk.boundary :=
    (row_path_union d p q J.cycle hv hee).trans J.image_eq_boundary
  have hBp : d.pathImage p ⊆ J.disk.boundary := huj ▸ subset_union_left
  have hBq : d.pathImage q ⊆ J.disk.boundary := huj ▸ subset_union_right
  let E : Set Plane := {d.vertexPoint a,d.vertexPoint b}
  have hR : R ∩ J.disk.boundary = E := by
    have he : Disjoint (W.leg i).edgeSet J.cycle.edgeSet :=
      (W.circle_edges_unused k).symm.mono_left (W.leg_edges_in_spanning i)
    change d.pathImage (W.leg i) ∩ J.disk.boundary = E
    rw [← J.image_eq_boundary, drawing_path_cycle_inter_of_edge_disjoint d _ _ he]
    change d.vertexPoint '' pathCycleVertices (W.leg i) J.cycle = E
    rw [hcontact,image_insert_eq,image_singleton]
  have heR : E ⊆ R := hR ▸ inter_subset_left
  have heB : E ⊆ J.disk.boundary := hR ▸ inter_subset_right
  have hpI : d.pathInterior p = d.pathImage p \ E := by
    simp only [LocalDrawing.pathInterior,hps',hpf',E]
  have hqI : d.pathInterior q = d.pathImage q \ E := by
    simp only [LocalDrawing.pathInterior,hqs',hqf',E,Set.pair_comm]
  have hc : J.disk.boundary = (d.pathInterior p ∪ d.pathInterior q) ∪ E := by
    ext x
    rw [hpI,hqI]
    change x ∈ J.disk.boundary ↔ ((x ∈ d.pathImage p ∧ x ∉ E) ∨
      (x ∈ d.pathImage q ∧ x ∉ E)) ∨ x ∈ E
    constructor
    · intro hx
      by_cases he : x ∈ E
      · exact Or.inr he
      · have h := huj.symm ▸ hx
        exact Or.inl (h.imp (fun h => ⟨h,he⟩) (fun h => ⟨h,he⟩))
    · rintro ((h|h)|h)
      · exact hBp h.1
      · exact hBq h.1
      · exact heB h
  have hpR : Disjoint (d.pathInterior p) R := by
    rw [hpI]
    exact disjoint_left.mpr (fun _ h h' => h.2 (hR ▸ ⟨h',hBp h.1⟩))
  have hqR : Disjoint (d.pathInterior q) R := by
    rw [hqI]
    exact disjoint_left.mpr (fun _ h h' => h.2 (hR ▸ ⟨h',hBq h.1⟩))
  have hVisit : (R ∩ J.disk.openDisk).Nonempty := by
    obtain ⟨t,ht⟩ := Set.ncard_eq_one.mp (W.top_contact i)
    have ht' : t ∈ pathCycleVertices (W.leg i) (W.cycles.circle (W.level i)).cycle :=
      ht.symm ▸ mem_singleton t
    refine ⟨d.vertexPoint t,Or.inl ⟨t,ht'.1,rfl⟩,W.cycles.nesting _ _ hk ?_⟩
    exact boundary_subset_closed_row _ ((W.cycles.circle (W.level i)).mem_boundary_iff_vertex _ |>.mpr ht'.2)
  obtain ⟨S⟩ := d.exists_drawn_closedCrosscutSides D.disk (W.leg i)
    (W.leg_nontrivial i) (W.leg_edges_local i) (W.leg_start_on_boundary i)
    (W.leg_finish_on_boundary i) (W.leg_interior_inside i)
  have hsides := S.opposite_arcs_of_traversed_disk (W.cycles_strictly_inside k)
    hc heR (d.pathInterior_preconnected p hp hpl) (d.pathInterior_preconnected q hq hql) hpR hqR hVisit
  let I := (W.cycles.circle ⟨0,W.w_positive⟩).disk
  have hI : I.openDisk ⊆ D.disk.closedDisk \ R := by
    intro x hx
    refine ⟨?_,fun hr => disjoint_left.mp (W.leg_avoids_innermost_openDisk i) hr hx⟩
    obtain ⟨u,_,rfl⟩ := W.cycles_strictly_inside ⟨0,W.w_positive⟩
      (show x ∈ I.closedDisk from by obtain ⟨v,_,rfl⟩ := hx; exact ⟨v,rfl⟩)
    exact ⟨u,rfl⟩
  have hord := S.awaySide_eq_either I.openDisk_isConnected hI
  have row (A B : JordanDisk) (P Q : GraphPath G)
      (hP : d.pathInterior P = d.pathImage P \ E)
      (hQ : d.pathInterior Q = d.pathImage Q \ E)
      (heP : E ⊆ d.pathImage P)
      (hBP : d.pathImage P ⊆ J.disk.boundary)
      (hU : d.pathImage P ∪ d.pathImage Q = J.disk.boundary)
      (hP' : d.pathInterior P ⊆ A.openDisk) (hQ' : d.pathInterior Q ⊆ B.openDisk)
      (hAB : A.closedDisk ∩ B.closedDisk = R)
      (hRA : R ⊆ A.closedDisk) (hQB : B.openDisk ⊆ B.closedDisk \ R) :
      J.disk.boundary ∩ A.closedDisk = d.pathImage P := by
    apply Subset.antisymm
    · rintro x ⟨hx,hxA⟩
      by_cases hxE : x ∈ E
      · exact heP hxE
      · have huse : x ∈ d.pathImage P ∪ d.pathImage Q := hU.symm ▸ hx
        rcases huse with h|h
        · exact h
        · have hxQ : x ∈ d.pathInterior Q := by rw [hQ]; exact ⟨h,hxE⟩
          have hB := hQB (hQ' hxQ)
          exact (hB.2 (hAB ▸ ⟨hxA,hB.1⟩)).elim
    · intro x hx
      refine ⟨hBP hx,?_⟩
      by_cases hxE : x ∈ E
      · exact hRA (heR hxE)
      · have hxP : x ∈ d.pathInterior P := by rw [hP]; exact ⟨hx,hxE⟩
        obtain ⟨t,_,ht⟩ := hP' hxP
        exact ⟨t,ht⟩
  -- The two orientations are swapped if the ordinary side is the second.
  have hpE : E ⊆ d.pathImage p := by
    rintro y (hy|hy)
    · exact Or.inl ⟨p.start,⟨0,rfl⟩,(congrArg d.vertexPoint hps').trans hy.symm⟩
    · exact Or.inl ⟨p.finish,⟨Fin.last p.length,rfl⟩,
        (congrArg d.vertexPoint hpf').trans (mem_singleton_iff.mp hy).symm⟩
  have hqE : E ⊆ d.pathImage q := by
    rintro y (hy|hy)
    · exact Or.inl ⟨q.finish,⟨Fin.last q.length,rfl⟩,(congrArg d.vertexPoint hqf').trans hy.symm⟩
    · exact Or.inl ⟨q.start,⟨0,rfl⟩,
        (congrArg d.vertexPoint hqs').trans (mem_singleton_iff.mp hy).symm⟩
  have rA : R ⊆ S.first.closedDisk :=
    (S.first_boundary ▸ (subset_union_right : R ⊆ S.firstArc ∪ R)).trans (boundary_subset_closed_row _)
  have rB : R ⊆ S.second.closedDisk :=
    (S.second_boundary ▸ (subset_union_right : R ⊆ S.secondArc ∪ R)).trans (boundary_subset_closed_row _)
  have rev := (inter_comm _ _).trans S.closed_inter
  have hUp : d.pathImage q ∪ d.pathImage p = J.disk.boundary := (union_comm _ _).trans huj
  rcases hsides with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hord with ⟨_,hord⟩|⟨_,hord⟩
  · refine ⟨a,b,hab,hcontact,q,p,hq,hp,Or.inr ⟨hqs',hqf',hps',hpf'⟩,(union_comm _ _).trans hee,hed.symm,
      (union_comm _ _).trans hv,?_⟩
    change J.disk.boundary ∩ awaySide D.disk.closedDisk R I.openDisk = d.pathImage q
    rw [hord]
    exact row _ _ _ _ hqI hpI hqE hBq hUp h₂ h₁ rev rB (S.first_open_subset _ _)
  · refine ⟨a,b,hab,hcontact,p,q,hp,hq,Or.inl ⟨hps',hpf',hqs',hqf'⟩,hee,hed,hv,
      ?_⟩
    change J.disk.boundary ∩ awaySide D.disk.closedDisk R I.openDisk = d.pathImage p
    rw [hord]
    exact row _ _ _ _ hpI hqI hpE hBp huj h₁ h₂ S.closed_inter rA (S.second_open_subset _ _)
  · refine ⟨a,b,hab,hcontact,p,q,hp,hq,Or.inl ⟨hps',hpf',hqs',hqf'⟩,hee,hed,hv,
      ?_⟩
    change J.disk.boundary ∩ awaySide D.disk.closedDisk R I.openDisk = d.pathImage p
    rw [hord]
    exact row _ _ _ _ hpI hqI hpE hBp huj h₁ h₂ rev rB (S.first_open_subset _ _)
  · refine ⟨a,b,hab,hcontact,q,p,hq,hp,Or.inr ⟨hqs',hqf',hps',hpf'⟩,(union_comm _ _).trans hee,hed.symm,
      (union_comm _ _).trans hv,?_⟩
    change J.disk.boundary ∩ awaySide D.disk.closedDisk R I.openDisk = d.pathImage q
    rw [hord]
    exact row _ _ _ _ hqI hpI hqE hBq hUp h₂ h₁ S.closed_inter rA (S.second_open_subset _ _)

/-- In nested ordinary sides, an ambient-interior point of the outer
leg cannot belong even to the closed side of the inner leg. -/
theorem DryWell.outer_leg_excluded_from_nested_closed_side {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) {i j : Fin W.legCount} (hij : i ≠ j)
    (hsub : W.ordinarySide j ⊆ W.ordinarySide i) {x : Plane}
    (hx : x ∈ D.disk.openDisk) (hi : x ∈ D.drawing.pathImage (W.leg i)) :
    x ∉ W.ordinarySide j := by
  obtain ⟨A,_,arc,hA,hAb,hArc,_,_⟩ := W.ordinarySide_eq_crosscut_disk i
  obtain ⟨B,_,arc',hB,hBb,hArc',_,_⟩ := W.ordinarySide_eq_crosscut_disk j
  have hBAsub : B.closedDisk ⊆ A.closedDisk := by rwa [hA,hB] at hsub
  have hip : x ∈ A.boundary := hAb.symm ▸ Or.inr hi
  have hOut : x ∉ D.disk.boundary := by
    rw [D.disk.boundary_eq_closed_sdiff_open]
    exact fun h => h.2 hx
  have hLeg (k : Fin W.legCount) (h : x ∈ D.drawing.pathImage (W.leg k)) :
      x ∈ D.drawing.pathInterior (W.leg k) := by
    refine ⟨h,?_⟩
    rintro (h|h)
    · exact hOut ((show x = D.drawing.vertexPoint (W.leg k).start from h).symm ▸
        W.leg_start_on_boundary k)
    · exact hOut ((mem_singleton_iff.mp h).symm ▸ W.leg_finish_on_boundary k)
  rw [hB]
  intro hcl
  have hob : x ∉ B.openDisk := by
    have hio : B.openDisk ⊆ A.openDisk := by
      rw [← B.interior_closedDisk_eq_openDisk,← A.interior_closedDisk_eq_openDisk]
      exact interior_mono hBAsub
    rw [A.boundary_eq_closed_sdiff_open] at hip
    exact fun h => hip.2 (hio h)
  have hb : x ∈ B.boundary := by
    rw [B.boundary_eq_closed_sdiff_open]
    exact ⟨hcl,hob⟩
  rw [hBb] at hb
  have hj := hb.resolve_left (fun h => hOut (hArc' h))
  exact disjoint_left.mp (W.legs_internally_disjoint i j hij) (hLeg i hi) (hLeg j hj)

/-- At a common higher row, true nested ordinary sides yield strict
containment of the actual circle rows, not just containment in ambient space. -/
theorem DryWell.circle_rows_strict_of_nested {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) {i j : Fin W.legCount} (hij : i ≠ j)
    (hsub : W.ordinarySide j ⊆ W.ordinarySide i)
    (k : Fin w) (hki : (W.level i).val < k.val) :
    (W.cycles.circle k).disk.boundary ∩ W.ordinarySide j ⊂
      (W.cycles.circle k).disk.boundary ∩ W.ordinarySide i := by
  have hin : (W.cycles.circle k).disk.boundary ∩ W.ordinarySide j ⊆
    (W.cycles.circle k).disk.boundary ∩ W.ordinarySide i := inter_subset_inter_right _ hsub
  refine ssubset_iff_subset_ne.mpr ⟨hin,?_⟩
  intro he
  obtain ⟨a,b,_,hc⟩ := Set.ncard_eq_two.mp (W.outer_contacts i k hki)
  have ha : a ∈ pathCycleVertices (W.leg i) (W.cycles.circle k).cycle :=
    hc.symm ▸ Or.inl rfl
  have hb := ((W.cycles.circle k).mem_boundary_iff_vertex _).mpr ha.2
  have hx := W.cycles_strictly_inside k (boundary_subset_closed_row _ hb)
  have hl : D.drawing.vertexPoint a ∈ D.drawing.pathImage (W.leg i) := Or.inl ⟨a,ha.1,rfl⟩
  obtain ⟨A,_,Aarc,hA,hAb,_,_,_⟩ := W.ordinarySide_eq_crosscut_disk i
  have haA : D.drawing.vertexPoint a ∈ A.boundary := hAb.symm ▸ Or.inr hl
  have hcl := boundary_subset_closed_row A haA
  have hm : D.drawing.vertexPoint a ∈ (W.cycles.circle k).disk.boundary ∩ W.ordinarySide i :=
    ⟨hb,hA.symm ▸ hcl⟩
  exact W.outer_leg_excluded_from_nested_closed_side hij hsub hx hl (show D.drawing.vertexPoint a ∈ (W.cycles.circle k).disk.boundary ∩ W.ordinarySide j from he.symm ▸ hm).2

/-- The two actual chosen graph rows inherit strict edge inclusion.
The outer/inner names refer to nesting of ordinary sides, not radial
nesting of the original circles (both rows belong to the very same circle). -/
theorem DryWell.nested_circle_row_edgeSet_strict {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) {i j : Fin W.legCount} (hij : i ≠ j)
    (hsub : W.ordinarySide j ⊆ W.ordinarySide i) (k : Fin w)
    (hki : (W.level i).val < k.val) (hkj : (W.level j).val < k.val) :
    ∃ (outerRow innerRow : GraphPath G),
      0 < outerRow.length ∧ 0 < innerRow.length ∧
      D.drawing.pathImage outerRow = (W.cycles.circle k).disk.boundary ∩ W.ordinarySide i ∧
      D.drawing.pathImage innerRow = (W.cycles.circle k).disk.boundary ∩ W.ordinarySide j ∧
      innerRow.edgeSet ⊂ outerRow.edgeSet := by
  obtain ⟨_,_,_,_,p,_,hp,_,_,_,_,_,hpI⟩ := W.circle_row_of_above_level i k hki
  obtain ⟨_,_,_,_,q,_,hq,_,_,he,_,_,hqI⟩ := W.circle_row_of_above_level j k hkj
  have hloc : q.edgeSet ⊆ D.drawing.localEdges := fun _ h =>
    (W.cycles.circle k).edges_local (he ▸ Or.inl h)
  refine ⟨p,q,hp,hq,hpI.symm,hqI.symm,?_⟩
  apply D.drawing.path_edgeSet_strict_of_image_strict q p hq hp hloc
  rw [← hpI,← hqI]
  exact W.circle_rows_strict_of_nested hij hsub k hki

#print axioms DryWell.nested_circle_row_edgeSet_strict
#print axioms DryWell.outer_leg_excluded_from_nested_closed_side
#print axioms DryWell.circle_rows_strict_of_nested
#print axioms DryWell.circle_row_of_above_level
#print axioms ClosedDiskCrosscutSides.opposite_arcs_of_traversed_disk
#print axioms LocalDrawing.pathInterior_preconnected
end Q23.Repair
