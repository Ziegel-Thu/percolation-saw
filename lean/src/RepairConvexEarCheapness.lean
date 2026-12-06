import RepairLinkageSemiChords
import RepairAdlerGraphBaseArc
import RepairConvexSuccessorSplice
import RepairLinkageClip

open Set
namespace Q23.Repair

private theorem baseArc_realized_of_vertex_points
    {G : FiniteMultigraph} {d : LocalDrawing G} (C : EmbeddedJordanCycle d)
    {P : Set Plane} {a b : Plane} {p q : G.Vertex}
    (R : JordanExteriorEar C.disk P a b) (ha : d.vertexPoint p = a) (hb : d.vertexPoint q = b)
    (hp : p ∈ C.cycle.vertexSet) (hq : q ∈ C.cycle.vertexSet) (hne : p ≠ q) :
    ∃ B : GraphPath G, 0 < B.length ∧ B.start = p ∧ B.finish = q ∧
      B.edgeSet ⊆ C.cycle.edgeSet ∧ d.pathImage B = R.baseArc := by
  subst a
  subst b
  obtain ⟨B,hpB,hs,hf,_,he,hi⟩ := R.baseArc_realized_by_graph_path C hp hq hne
  exact ⟨B,hpB,hs,hf,he,hi⟩

/-- Any boundary point approached through the original path outside the disk
is a physical shared vertex, even when the paths share whole boundary edges.
Indeed, remove the base edges: the leftover finite trace is closed, still
contains every exterior point, and has disjoint edge support from the base. -/
theorem original_vertex_of_boundary_closure_exterior_path
    {G : FiniteMultigraph} {d : LocalDrawing G} (p : GraphPath G)
    (J : EmbeddedJordanCycle d) {x : Plane}
    (hxJ : x ∈ J.disk.boundary)
    (hxC : x ∈ closure (d.pathImage p \ J.disk.closedDisk)) :
    ∃ v : G.Vertex, v ∈ p.vertexSet ∧ v ∈ J.cycle.vertexSet ∧ d.vertexPoint v = x := by
  let E := p.edgeSet \ J.cycle.edgeSet
  let X := d.graphImage p.vertexSet E
  have hX : IsClosed X := by
    apply IsClosed.union
    · exact (Set.finite_range p.vertex).image _ |>.isClosed
    · apply ((Set.finite_range p.edge).subset (show E ⊆ p.edgeSet from sdiff_subset)).isClosed_biUnion
      intro e _
      by_cases hl : e ∈ d.localEdges
      · simpa [LocalDrawing.edgeImage, hl] using (isCompact_range (d.arc_continuous e hl)).isClosed
      · simp [LocalDrawing.edgeImage, hl]
  have hsub : d.pathImage p \ J.disk.closedDisk ⊆ X := by
    rintro z ⟨hz,hout⟩
    rcases hz with hz|hz
    · exact Or.inl hz
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨hE,hI⟩ := mem_iUnion.mp he
      have hn : e ∉ J.cycle.edgeSet := by
        intro he
        have hB : z ∈ J.disk.boundary := J.image_eq_boundary ▸
          Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,hI⟩⟩)
        rw [J.disk.boundary_eq_closed_sdiff_open] at hB
        exact hout hB.1
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨⟨hE,hn⟩,hI⟩⟩)
  have hx : x ∈ X ∩ d.cycleImage J.cycle := ⟨closure_minimal hsub hX hxC, J.image_eq_boundary ▸ hxJ⟩
  have hE (e : G.Edge) (he : e ∈ E) : G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
    have h : e ∈ p.edgeSet := he.1
    obtain ⟨i,rfl⟩ := h
    rcases p.incidence i with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨⟨i.castSucc,h1.symm⟩,⟨i.succ,h2.symm⟩⟩
    · exact ⟨⟨i.succ,h1.symm⟩,⟨i.castSucc,h2.symm⟩⟩
  have hC (e : G.Edge) (he : e ∈ J.cycle.edgeSet) :
      G.src e ∈ J.cycle.vertexSet ∧ G.dst e ∈ J.cycle.vertexSet := by
    obtain ⟨i,rfl⟩ := he
    rcases J.cycle.incidence i with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨⟨i,h1.symm⟩,⟨_,h2.symm⟩⟩
    · exact ⟨⟨_,h1.symm⟩,⟨i,h2.symm⟩⟩
  have hd : Disjoint E J.cycle.edgeSet := disjoint_left.mpr fun _ h => h.2
  change x ∈ d.graphImage p.vertexSet E ∩ d.graphImage J.cycle.vertexSet J.cycle.edgeSet at hx
  rw [drawing_graphImage_inter_of_edge_disjoint d _ _ _ _ hd hE hC] at hx
  obtain ⟨v,hv,he⟩ := hx
  exact ⟨v,hv.1,hv.2,he⟩

/-- An actual original-path exterior semicord cannot have a clear
boundary shortcut in a cheapest linkage. This endpoint-identification
wrapper assumes disjoint circle-edge and linkage-edge sets, as in the
paper's reduced setting. The previous geometric splice does not. -/
theorem ear_base_hit_other_path_of_cheap_linkage
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hcheap : CheapestPairedLinkage C L)
    (j o : Fin n) {W : Set Plane}
    (hW : W ∈ diskSegments (L.image D.drawing) (C.circle o).disk)
    {x y : Plane} (f : Path x y) (hf : Function.Injective f) (hfW : range f = W)
    (g : LinkageInternalSemichord (C.circle j).disk f)
    (R : JordanExteriorEar (C.circle j).disk g.traceClosed (f g.source) (f g.target)) :
    ∃ i t : Fin L.count, t ≠ i ∧
      W ⊆ D.drawing.pathImage (L.path i) ∧
      (D.drawing.pathImage (L.path t) ∩ (R.baseArc \ {f g.source,f g.target})).Nonempty := by
  let d := D.drawing
  let J := C.circle j
  obtain ⟨i,z,hz,hW'⟩ := L.diskSegment_of_single_path d (C.circle o).disk hlocal hW
  have hWP : W ⊆ d.pathImage (L.path i) := by
    rw [hW']
    exact (connectedComponentIn_subset _ _).trans inter_subset_left
  have hU : g.traceClosed ⊆ d.pathImage (L.path i) := by
    rintro _ ⟨t,_,rfl⟩
    exact hWP (hfW ▸ ⟨t,rfl⟩)
  have hA₀ := Path.q23_schoenflies_isArcBetween g.arc (g.arc_injective hf)
  rw [g.arc_range] at hA₀
  obtain ⟨_,hcl⟩ := exterior_semicord_open_connected_closure J.disk hA₀
    g.source_mem g.target_mem g.traceClosed_sdiff_endpoints_exterior
  have at_contact (t : UnitInterval) (ht : f t ∈ J.disk.boundary)
      (htU : f t ∈ g.traceClosed) :
      ∃ v : G.Vertex, v ∈ (L.path i).vertexSet ∧ v ∈ J.cycle.vertexSet ∧
        d.vertexPoint v = f t :=
    original_vertex_of_boundary_closure_exterior_path (L.path i) J ht
      (closure_mono (sdiff_subset_sdiff hU Subset.rfl) (hcl htU))
  obtain ⟨v,hvL,hvJ,hvF⟩ := at_contact g.source g.source_mem
    ⟨g.source,left_mem_Icc.mpr g.source_lt_target.le,rfl⟩
  obtain ⟨w,hwL,hwJ,hwF⟩ := at_contact g.target g.target_mem
    ⟨g.target,right_mem_Icc.mpr g.source_lt_target.le,rfl⟩
  have hvw : v ≠ w := by
    intro h
    exact g.source_lt_target.ne (hf (hvF.symm.trans (h ▸ hwF)))
  obtain ⟨B,hBp,hs,hf',he,hi⟩ := baseArc_realized_of_vertex_points J R hvF hwF hvJ hwJ hvw
  have hArc := Path.q23_schoenflies_isArcBetween g.arc (g.arc_injective hf)
  rw [g.arc_range,← hvF,← hwF,← hs,← hf'] at hArc
  have hOff : g.traceClosed \ {d.vertexPoint B.start,d.vertexPoint B.finish} ⊆ J.disk.boundaryᶜ := by
    rw [hs,hf',hvF,hwF]
    intro z hz hB
    apply g.traceClosed_sdiff_endpoints_exterior hz
    rw [J.disk.boundary_eq_closed_sdiff_open] at hB
    exact hB.1
  obtain ⟨t,ht,z,hzB,hzt⟩ := CheapestPairedLinkage.free_base_bridge_hits_other_path C L
    hcheap i j hlocal B hBp he (hs ▸ hvL) (hf' ▸ hwL)
    (fun h => hvw (hs.symm.trans (h.trans hf')))
    (hs ▸ hvJ) (hf' ▸ hwJ) _ hU hArc hOff
  refine ⟨i,t,ht,hWP,d.vertexPoint z,(d.vertex_mem_pathImage_iff (L.path t) z).mpr hzt,
    hi ▸ (d.vertex_mem_pathImage_iff B z).mpr hzB,?_⟩
  rw [← hvF,← hwF]
  rintro (h|h)
  · exact disjoint_left.mp (L.disjoint_vertices i t (Ne.symm ht))
      ((d.vertex_injective h).symm ▸ hvL) hzt
  · exact disjoint_left.mp (L.disjoint_vertices i t (Ne.symm ht))
      ((d.vertex_injective h).symm ▸ hwL) hzt

#print axioms original_vertex_of_boundary_closure_exterior_path
#print axioms ear_base_hit_other_path_of_cheap_linkage

/-- For a real graph path, the *anchors* of its strict exterior semicords
are finite, even if an entire edge of the boundary is followed in between.
This is the finiteness actually needed for minimal-ear selection. -/
theorem finite_semichords_of_drawn_path
    {G : FiniteMultigraph} {d : LocalDrawing G} (p : GraphPath G)
    (J : EmbeddedJordanCycle d) {x y : Plane}
    (f : Path x y) (hf : Function.Injective f) (hsub : range f ⊆ d.pathImage p) :
    Finite (LinkageInternalSemichord J.disk f) := by
  let K := f ⁻¹' (d.vertexPoint '' p.vertexSet)
  have hK : K.Finite := ((finite_range p.vertex).image d.vertexPoint).preimage hf.injOn
  letI : Finite K := hK.to_subtype
  have anchors (g : LinkageInternalSemichord J.disk f) :
      g.source ∈ K ∧ g.target ∈ K := by
    have hA := Path.q23_schoenflies_isArcBetween g.arc (g.arc_injective hf)
    rw [g.arc_range] at hA
    obtain ⟨_,hcl⟩ := exterior_semicord_open_connected_closure J.disk hA
      g.source_mem g.target_mem g.traceClosed_sdiff_endpoints_exterior
    have hX : g.traceClosed ⊆ d.pathImage p := by
      rintro _ ⟨t,_,rfl⟩
      exact hsub ⟨t,rfl⟩
    have at_anchor (t : UnitInterval) (ht : f t ∈ J.disk.boundary)
        (htU : f t ∈ g.traceClosed) : t ∈ K := by
      obtain ⟨v,hv,_,he⟩ := original_vertex_of_boundary_closure_exterior_path p J ht
        (closure_mono (sdiff_subset_sdiff hX Subset.rfl) (hcl htU))
      exact ⟨v,hv,he⟩
    exact ⟨at_anchor g.source g.source_mem
      ⟨g.source,left_mem_Icc.mpr g.source_lt_target.le,rfl⟩,
      at_anchor g.target g.target_mem
      ⟨g.target,right_mem_Icc.mpr g.source_lt_target.le,rfl⟩⟩
  let ff : LinkageInternalSemichord J.disk f → K × K :=
    fun g => (⟨g.source,(anchors g).1⟩,⟨g.target,(anchors g).2⟩)
  apply Finite.of_injective ff
  intro g h he
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun p : K × K => p.1.val) he
  · exact congrArg (fun p : K × K => p.2.val) he

/-- The finite collection required by the minimal-ear argument exists for
any genuine linkage segment, with or without full circle-edge contacts. -/
theorem finite_semichords_of_diskSegment
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges) (j o : Fin n)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image D.drawing) (C.circle o).disk)
    {x y : Plane} (f : Path x y) (hf : Function.Injective f) (hfW : range f = W) :
    Finite (LinkageInternalSemichord (C.circle j).disk f) := by
  obtain ⟨i,z,hz,hW'⟩ := L.diskSegment_of_single_path D.drawing (C.circle o).disk hlocal hW
  apply finite_semichords_of_drawn_path (L.path i) (C.circle j) f hf
  rw [hfW,hW']
  exact (connectedComponentIn_subset _ _).trans inter_subset_left

/-- The minimal ear of all actual internal exterior components, with
the face-exclusion output required directly by the Case B adapter. -/
theorem exists_minimal_indexed_semichord_ear_of_finite {x y : Plane} (A : JordanDisk) (f : Path x y)
    (hf : Function.Injective f) (hfin : Finite (LinkageInternalSemichord A f))
    (hNonempty : Nonempty (LinkageInternalSemichord A f)) :
    ∃ g : LinkageInternalSemichord A f, ∃ R : JordanExteriorEar A
      g.traceClosed (f g.source) (f g.target),
      ∀ z ∈ range f \ A.closedDisk,
        connectedComponentIn (range f \ A.closedDisk) z ⊆ f '' Ioo 0 1 →
        Disjoint (connectedComponentIn (range f \ A.closedDisk) z) R.ear.openDisk := by
  letI : Finite (LinkageInternalSemichord A f) := hfin
  letI : Nonempty (LinkageInternalSemichord A f) := hNonempty
  have ho (i : LinkageInternalSemichord A f) :
      range i.arc \ {f i.source,f i.target} ⊆ A.closedDiskᶜ := by
    rw [i.arc_range]
    exact i.traceClosed_sdiff_endpoints_exterior
  have hd (i j : LinkageInternalSemichord A f) (hne : i ≠ j) :
      Disjoint (range i.arc \ A.closedDisk) (range j.arc \ A.closedDisk) := by
    rw [i.arc_range,j.arc_range,← i.traceOpen_eq_sdiff_closedDisk,← j.traceOpen_eq_sdiff_closedDisk]
    exact i.traceOpen_disjoint j hf hne
  obtain ⟨i,R,hR⟩ := exists_adler_minimal_exterior_ear_for_paths A
    (fun i : LinkageInternalSemichord A f => f i.source) (fun i => f i.target)
    (fun i => i.arc) (fun i => i.arc_injective hf) (fun i => i.source_mem)
    (fun i => i.target_mem) ho hd
  have hTrace : range i.arc = i.traceClosed := i.arc_range
  let R' : JordanExteriorEar A i.traceClosed (f i.source) (f i.target) := {
    ear := R.ear
    glued := R.glued
    baseArc := R.baseArc
    remainingArc := R.remainingArc
    base_arc := R.base_arc
    remaining_arc := R.remaining_arc
    arc_union := R.arc_union
    arc_inter := R.arc_inter
    ear_boundary := R.ear_boundary.trans (congrArg (fun X => R.baseArc ∪ X) hTrace)
    glued_boundary := R.glued_boundary.trans (congrArg (fun X => R.remainingArc ∪ X) hTrace)
    closed_union := R.closed_union
    closed_inter := R.closed_inter
    open_disjoint := R.open_disjoint
    exposed := R.exposed.trans hTrace }
  refine ⟨i,R',?_⟩
  intro z hz hsub
  have hS : connectedComponentIn (range f \ A.closedDisk) z ∈
      components (range f \ A.closedDisk) := ⟨z,hz,rfl⟩
  have hx : x ∉ connectedComponentIn (range f \ A.closedDisk) z := by
    intro h
    obtain ⟨t,ht,hEq⟩ := hsub h
    have ht0 := hf (hEq.trans f.source.symm)
    exact (lt_irrefl (0 : UnitInterval)) (ht0 ▸ ht.1)
  have hy : y ∉ connectedComponentIn (range f \ A.closedDisk) z := by
    intro h
    obtain ⟨t,ht,hEq⟩ := hsub h
    have ht1 := hf (hEq.trans f.target.symm)
    exact (lt_irrefl (1 : UnitInterval)) (ht1 ▸ ht.2)
  obtain ⟨j,hj⟩ := exists_indexed_internal_semichord A f hf hS hx hy
  have hdj := hR j
  rw [j.arc_range,← j.traceOpen_eq_sdiff_closedDisk,hj] at hdj
  exact hdj


#print axioms finite_semichords_of_drawn_path
#print axioms finite_semichords_of_diskSegment
#print axioms exists_minimal_indexed_semichord_ear_of_finite
end Q23.Repair
