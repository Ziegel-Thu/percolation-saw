import RepairSchoenfliesClosedCrosscut
import RepairTightenChord
import RepairConvexTightContact

open Set
namespace Q23.Repair

/-- The two genuine side disks are realized by fully drawn cycles of the
original graph. The contour cycles need not be distinct in edge set when
the graph is a multigraph, but their geometric boundaries are prescribed. -/
structure GraphCrosscutSides {G : FiniteMultigraph} {d : LocalDrawing G}
    (C : EmbeddedJordanCycle d) (p : GraphPath G) where
  sides : ClosedDiskCrosscutSides C.disk (d.pathImage p)
  first : EmbeddedJordanCycle d
  second : EmbeddedJordanCycle d
  first_boundary : first.disk.boundary = sides.first.boundary
  second_boundary : second.disk.boundary = sides.second.boundary
  first_closed : first.disk.closedDisk = sides.first.closedDisk
  second_closed : second.disk.closedDisk = sides.second.closedDisk
  first_edges : first.cycle.edgeSet ⊆ C.cycle.edgeSet ∪ p.edgeSet
  second_edges : second.cycle.edgeSet ⊆ C.cycle.edgeSet ∪ p.edgeSet

private theorem match_side_open {X A B U V : Set Plane}
    (hAB : X = A ∪ B) (hUV : X = U ∪ V)
    (oA : IsOpen A) (oB : IsOpen B) (oU : IsOpen U) (oV : IsOpen V)
    (dAB : Disjoint A B) (dUV : Disjoint U V)
    (pA : IsPreconnected A) (pU : IsPreconnected U)
    (h : (A ∩ U).Nonempty) : A = U := by
  apply Subset.antisymm
  · apply pA.subset_left_of_subset_union oU oV dUV ?_ h
    rw [← hUV,hAB]
    exact subset_union_left
  · refine pU.subset_left_of_subset_union oA oB dAB ?_ ?_
    · rw [← hAB,hUV]
      exact subset_union_left
    · rwa [inter_comm]

private theorem JordanDisk.same_closed_boundary_of_open (A B : JordanDisk)
    (h : A.openDisk = B.openDisk) : A.closedDisk = B.closedDisk ∧ A.boundary = B.boundary := by
  refine ⟨by rw [← A.closure_openDisk,h,B.closure_openDisk],?_⟩
  rw [A.boundary_eq_frontier,B.boundary_eq_frontier,h]

/-- Composition step: once two drawn cycles realize an open-side partition,
they match exactly the two closed-side disks already built by a crosscut.
The matching is insensitive to the order of the two candidates. -/
theorem graphCrosscutSides_of_open_partition {G : FiniteMultigraph} {d : LocalDrawing G}
    (C : EmbeddedJordanCycle d) (p : GraphPath G)
    (S : ClosedDiskCrosscutSides C.disk (d.pathImage p)) (J K : EmbeddedJordanCycle d)
    (hcover : C.disk.openDisk \ d.pathImage p = J.disk.openDisk ∪ K.disk.openDisk)
    (hdis : Disjoint J.disk.openDisk K.disk.openDisk)
    (hJ : J.cycle.edgeSet ⊆ C.cycle.edgeSet ∪ p.edgeSet)
    (hK : K.cycle.edgeSet ⊆ C.cycle.edgeSet ∪ p.edgeSet) : Nonempty (GraphCrosscutSides C p) := by
  have hs1 := S.first.openDisk_isConnected
  have hs2 := S.second.openDisk_isConnected
  have hj := J.disk.openDisk_isConnected
  have hk := K.disk.openDisk_isConnected
  have matchFirst (U V : EmbeddedJordanCycle d)
      (hcov : C.disk.openDisk \ d.pathImage p = U.disk.openDisk ∪ V.disk.openDisk)
      (hd : Disjoint U.disk.openDisk V.disk.openDisk)
      (h : (S.first.openDisk ∩ U.disk.openDisk).Nonempty)
      (hu : U.cycle.edgeSet ⊆ C.cycle.edgeSet ∪ p.edgeSet)
      (hv : V.cycle.edgeSet ⊆ C.cycle.edgeSet ∪ p.edgeSet) :
      Nonempty (GraphCrosscutSides C p) := by
    have h1 := match_side_open S.open_union hcov S.first.openDisk_isOpen S.second.openDisk_isOpen
      U.disk.openDisk_isOpen V.disk.openDisk_isOpen S.open_disjoint hd hs1.isPreconnected
      U.disk.openDisk_isConnected.isPreconnected h
    obtain ⟨x,hx⟩ := hs2.nonempty
    have hxV : x ∈ V.disk.openDisk := by
      have hxall : x ∈ U.disk.openDisk ∪ V.disk.openDisk := hcov ▸ S.open_union.symm ▸ Or.inr hx
      exact hxall.resolve_left (fun hnot =>
        Set.disjoint_left.mp S.open_disjoint (h1 ▸ hnot) hx)
    have h2 := match_side_open (S.open_union.trans (union_comm _ _))
      (hcov.trans (union_comm _ _)) S.second.openDisk_isOpen S.first.openDisk_isOpen
      V.disk.openDisk_isOpen U.disk.openDisk_isOpen S.open_disjoint.symm hd.symm hs2.isPreconnected
      V.disk.openDisk_isConnected.isPreconnected ⟨x,hx,hxV⟩
    obtain ⟨hc1,hb1⟩ := U.disk.same_closed_boundary_of_open S.first h1.symm
    obtain ⟨hc2,hb2⟩ := V.disk.same_closed_boundary_of_open S.second h2.symm
    exact ⟨⟨S,U,V,hb1,hb2,hc1,hc2,hu,hv⟩⟩
  obtain ⟨x,hx⟩ := hs1.nonempty
  have hxall : x ∈ J.disk.openDisk ∪ K.disk.openDisk := hcover ▸ S.open_union.symm ▸ Or.inl hx
  rcases hxall with hxJ | hxK
  · exact matchFirst J K hcover hdis ⟨x,hx,hxJ⟩ hJ hK
  · exact matchFirst K J (hcover.trans (union_comm _ _)) hdis.symm ⟨x,hx,hxK⟩ hK hJ

private theorem graphImage_union_support {G : FiniteMultigraph} (d : LocalDrawing G)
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
    · exact Or.inl (Or.inr ⟨e,⟨he,hz⟩⟩)
    · exact Or.inr (Or.inr ⟨e,⟨he,hz⟩⟩)

private theorem graphImage_path_inter {G : FiniteMultigraph} (d : LocalDrawing G)
    (p q : GraphPath G) (h : Disjoint p.edgeSet q.edgeSet) :
    d.pathImage p ∩ d.pathImage q = d.vertexPoint '' (p.vertexSet ∩ q.vertexSet) := by
  have ends (p : GraphPath G) (e : G.Edge) (he : e ∈ p.edgeSet) :
      G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
    obtain ⟨i,rfl⟩ := he
    rcases p.incidence i with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨⟨i.castSucc,h1.symm⟩,⟨i.succ,h2.symm⟩⟩
    · exact ⟨⟨i.succ,h1.symm⟩,⟨i.castSucc,h2.symm⟩⟩
  exact drawing_graphImage_inter_of_edge_disjoint d _ _ _ _ h (ends p) (ends q)

private theorem path_endpoints_distinct {G : FiniteMultigraph} (p : GraphPath G)
    (hp : 0 < p.length) : p.start ≠ p.finish := by
  intro h
  have hh := congrArg Fin.val (p.vertex_injective h)
  change 0 = p.length at hh
  omega

private theorem proper_path_support {G : FiniteMultigraph} {d : LocalDrawing G}
    (C : EmbeddedJordanCycle d) (p : GraphPath G)
    (hinside : d.pathInterior p ⊆ C.disk.openDisk) :
    (p.vertexSet ∩ C.cycle.vertexSet ⊆ {p.start,p.finish}) ∧
    Disjoint p.edgeSet C.cycle.edgeSet := by
  refine ⟨?_,?_⟩
  · rintro v ⟨hvp,hvc⟩
    by_contra! hn
    have hx : d.vertexPoint v ∈ d.pathInterior p := by
      refine ⟨Or.inl ⟨v,hvp,rfl⟩,?_⟩
      rintro (h | h)
      · exact hn (Or.inl (d.vertex_injective h))
      · exact hn (Or.inr (d.vertex_injective h))
    have hb := (C.mem_boundary_iff_vertex v).mpr hvc
    rw [C.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 (hinside hx)
  · apply Set.disjoint_left.mpr
    intro e hep hec
    have he := C.edges_local hec
    let t : UnitInterval := ⟨(1:ℝ)/2,by constructor <;> norm_num⟩
    have ht0 : t ≠ intervalZero := by
      intro h
      have hh := congrArg Subtype.val h
      change (1:ℝ)/2 = 0 at hh
      norm_num at hh
    have ht1 : t ≠ intervalOne := by
      intro h
      have hh := congrArg Subtype.val h
      change (1:ℝ)/2 = 1 at hh
      norm_num at hh
    have hb : d.edgeArc e he t ∈ C.disk.boundary := by
      rw [← C.image_eq_boundary]
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hec,mem_iUnion.mpr ⟨he,t,rfl⟩⟩⟩)
    have hx : d.edgeArc e he t ∈ d.pathInterior p := by
      refine ⟨Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hep,mem_iUnion.mpr ⟨he,t,rfl⟩⟩⟩),?_⟩
      rintro (h | h)
      · exact d.arc_avoids_vertices e he t ht0 ht1 _ h
      · exact d.arc_avoids_vertices e he t ht0 ht1 _ h
    rw [C.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 (hinside hx)

private noncomputable abbrev H := Q23.External.planeHomeomorph

/-- Each proper path crosscut of a drawn graph cycle produces two actual
graph cycles realizing the two closed side disks. All support comes from
the original boundary cycle or the cut path. -/
theorem exists_graphCrosscutSides {G : FiniteMultigraph} {d : LocalDrawing G}
    (C : EmbeddedJordanCycle d) (p : GraphPath G) (hp : 0 < p.length)
    (hlocal : p.edgeSet ⊆ d.localEdges)
    (hstart : d.vertexPoint p.start ∈ C.disk.boundary)
    (hfinish : d.vertexPoint p.finish ∈ C.disk.boundary)
    (hinside : d.pathInterior p ⊆ C.disk.openDisk) :
    Nonempty (GraphCrosscutSides C p) := by
  obtain ⟨S⟩ := d.exists_drawn_closedCrosscutSides C.disk p hp hlocal hstart hfinish hinside
  have hne := path_endpoints_distinct p hp
  have hsv := (C.mem_boundary_iff_vertex p.start).mp hstart
  have hfv := (C.mem_boundary_iff_vertex p.finish).mp hfinish
  obtain ⟨i,hi⟩ := hsv
  obtain ⟨j,hj⟩ := hfv
  have hij : i ≠ j := by
    intro h
    subst j
    exact hne (hi.symm.trans hj)
  obtain ⟨a,b,ha,hb,has,haf,hbs,hbf,hE,hdis,hV,hVI⟩ :=
    graphCycle_arc_partition C.cycle i j hij
  have haE : a.edgeSet ⊆ C.cycle.edgeSet := by rw [← hE]; exact subset_union_left
  have hbE : b.edgeSet ⊆ C.cycle.edgeSet := by rw [← hE]; exact subset_union_right
  have haV : a.vertexSet ⊆ C.cycle.vertexSet := by rw [← hV]; exact subset_union_left
  have hbV : b.vertexSet ⊆ C.cycle.vertexSet := by rw [← hV]; exact subset_union_right
  rw [hi] at has hbf
  rw [hj] at haf hbs
  obtain ⟨hrV,hrE⟩ := proper_path_support C p hinside
  obtain ⟨ar,harl,hares,haref,harV,harE⟩ := graphPath_reverse_exists a
  obtain ⟨c₁,hc₁v,hc₁e⟩ := graphCycle_of_two_paths p ar hp (by omega) hne
    (hares.trans haf) (haref.trans has) (by rw [harV]; exact Subset.trans (inter_subset_inter_right _ haV) hrV)
    (by rw [harE]; exact hrE.mono_right haE)
  obtain ⟨c₂,hc₂v,hc₂e⟩ := graphCycle_of_two_paths p b hp hb hne hbs hbf
    (Subset.trans (inter_subset_inter_right _ hbV) hrV) (hrE.mono_right hbE)
  have hC₁ : c₁.edgeSet ⊆ C.cycle.edgeSet ∪ p.edgeSet := by
    rw [hc₁e,harE,union_comm p.edgeSet a.edgeSet]
    exact union_subset_union_left _ haE
  have hC₂ : c₂.edgeSet ⊆ C.cycle.edgeSet ∪ p.edgeSet := by
    rw [hc₂e,union_comm p.edgeSet b.edgeSet]
    exact union_subset_union_left _ hbE
  obtain ⟨J,hJ⟩ := d.exists_embeddedJordanCycle c₁ (hC₁.trans (union_subset C.edges_local hlocal))
  obtain ⟨K,hK⟩ := d.exists_embeddedJordanCycle c₂ (hC₂.trans (union_subset C.edges_local hlocal))
  have hAr : d.pathImage ar = d.pathImage a := by
    unfold LocalDrawing.pathImage
    rw [harV,harE]
  have hBJ : J.disk.boundary = d.pathImage a ∪ d.pathImage p := by
    rw [← J.image_eq_boundary,hJ,← graphImage_union_support d p ar c₁ hc₁v.symm hc₁e.symm,
      hAr,union_comm]
  have hBK : K.disk.boundary = d.pathImage b ∪ d.pathImage p := by
    rw [← K.image_eq_boundary,hK,← graphImage_union_support d p b c₂ hc₂v.symm hc₂e.symm,union_comm]
  have hBcov : d.pathImage a ∪ d.pathImage b = C.disk.boundary :=
    (graphImage_union_support d a b C.cycle hV hE).trans C.image_eq_boundary
  have hBI : d.pathImage a ∩ d.pathImage b =
      {d.vertexPoint p.start,d.vertexPoint p.finish} := by
    rw [graphImage_path_inter d a b hdis]
    apply Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩
      rcases hVI hu with rfl | rfl
      · exact Or.inl (congrArg d.vertexPoint hi)
      · exact Or.inr (congrArg d.vertexPoint hj)
    · rintro _ (rfl | rfl)
      · exact ⟨p.start,⟨⟨0,has⟩,⟨Fin.last b.length,hbf⟩⟩,rfl⟩
      · exact ⟨p.finish,⟨⟨Fin.last a.length,haf⟩,⟨0,hbs⟩⟩,rfl⟩
  let x := H.symm (d.vertexPoint p.start)
  let y := H.symm (d.vertexPoint p.finish)
  have hx : x ∈ H ⁻¹' C.disk.boundary := by
    change H (H.symm (d.vertexPoint p.start)) ∈ C.disk.boundary
    rwa [H.apply_symm_apply]
  have hy : y ∈ H ⁻¹' C.disk.boundary := by
    change H (H.symm (d.vertexPoint p.finish)) ∈ C.disk.boundary
    rwa [H.apply_symm_apply]
  have hCut : Schoenflies.IsCutPair (H ⁻¹' C.disk.boundary) x y
      (H ⁻¹' d.pathImage a) (H ⁻¹' d.pathImage b) := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [has,haf,x,y] using d.drawn_path_schoenflies_arc a ha (haE.trans C.edges_local)
    · simpa only [hbs,hbf,x,y] using (d.drawn_path_schoenflies_arc b hb (hbE.trans C.edges_local)).reverse
    · rw [← preimage_union,hBcov]
    · rw [← preimage_inter,hBI]
      ext z
      change (H z = d.vertexPoint p.start ∨ H z = d.vertexPoint p.finish) ↔ (z = x ∨ z = y)
      constructor
      · rintro (h | h)
        · exact Or.inl (H.injective (h.trans (H.apply_symm_apply _).symm))
        · exact Or.inr (H.injective (h.trans (H.apply_symm_apply _).symm))
      · rintro (rfl | rfl)
        · exact Or.inl (H.apply_symm_apply _)
        · exact Or.inr (H.apply_symm_apply _)
  have hin' : (H ⁻¹' d.pathImage p) \ {x,y} ⊆ Schoenflies.inside (H ⁻¹' C.disk.boundary) := by
    rw [C.disk.schoenflies_inside_eq]
    intro z hz
    apply hinside
    refine ⟨hz.1,?_⟩
    rintro (h | h)
    · exact hz.2 (Or.inl (H.injective (h.trans (H.apply_symm_apply _).symm)))
    · exact hz.2 (Or.inr (H.injective (h.trans (H.apply_symm_apply _).symm)))
  obtain ⟨hc,hd,_⟩ := schoenflies_crosscut_exact C.disk.boundary_isJordanCurve
    (d.drawn_path_schoenflies_arc p hp hlocal) hx hy hin' hCut
  rw [← preimage_union,← preimage_union,← hBJ,← hBK,C.disk.schoenflies_inside_eq,
    J.disk.schoenflies_inside_eq,K.disk.schoenflies_inside_eq,← preimage_sdiff,← preimage_union] at hc
  rw [← preimage_union,← preimage_union,← hBJ,← hBK,J.disk.schoenflies_inside_eq,
    K.disk.schoenflies_inside_eq] at hd
  refine graphCrosscutSides_of_open_partition C p S J K (H.surjective.preimage_injective hc)
    ?_ (hJ ▸ hC₁) (hK ▸ hC₂)
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have ht : H.symm z ∈ H ⁻¹' J.disk.openDisk := by
    change H (H.symm z) ∈ J.disk.openDisk
    rwa [H.apply_symm_apply]
  have ht' : H.symm z ∈ H ⁻¹' K.disk.openDisk := by
    change H (H.symm z) ∈ K.disk.openDisk
    rwa [H.apply_symm_apply]
  exact Set.disjoint_left.mp hd ht ht'

/-- The full original graph realization obligation. The graph cycles use
the very same disk parameterizations chosen by the crosscut certificate. -/
theorem graph_chord_sides_realized : GraphChordSidesRealized := by
  intro G d J p hp _ hl hs hf hin
  obtain ⟨R⟩ := exists_graphCrosscutSides J p hp hl
    ((J.mem_boundary_iff_vertex p.start).mpr hs)
    ((J.mem_boundary_iff_vertex p.finish).mpr hf) hin
  let A : EmbeddedJordanCycle d :=
    ⟨R.first.cycle,R.sides.first,R.first.edges_local,R.first.image_eq_boundary.trans R.first_boundary⟩
  let B : EmbeddedJordanCycle d :=
    ⟨R.second.cycle,R.sides.second,R.second.edges_local,
      R.second.image_eq_boundary.trans R.second_boundary⟩
  exact ⟨R.sides,A,B,rfl,rfl⟩

/-- Adler's preceding-contact clause with no remaining topology hypothesis. -/
theorem convex_preceding_contact_actual {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G) (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ o : Fin n, o.val + 1 = n → ∀ a,
      D.drawing.vertexPoint (L.path a).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle o).disk.closedDisk) :
    ConvexPrecedingContact C L :=
  convex_preceding_contact_of_graph_sides graph_chord_sides_realized C L htight hlocal hends

#print axioms graphCrosscutSides_of_open_partition
#print axioms exists_graphCrosscutSides
#print axioms graph_chord_sides_realized
#print axioms convex_preceding_contact_actual
end Q23.Repair
