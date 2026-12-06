import RepairAdlerSuccessorArc
import RepairLinkageBoundaryContacts
import RepairAdlerReducedChordShape
import RepairConvexSuccessorSplice
import RepairConvexEarCheapness
import RepairAdlerChordShapeActual

open Set
namespace Q23.Repair

private noncomputable abbrev F := Q23.External.planeHomeomorph

private theorem successor_subpath_inj {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) {a b : UnitInterval} (hab : a < b) :
    Function.Injective (f.subpath a b) := by
  intro s t h
  change f (Icc.convexComb a b s) = f (Icc.convexComb a b t) at h
  have he := congrArg Subtype.val (hf h)
  change (1 - s.val) * a.val + s.val * b.val =
    (1 - t.val) * a.val + t.val * b.val at he
  have hp : 0 < b.val - a.val := sub_pos.mpr hab
  have hm : (s.val - t.val) * (b.val - a.val) = 0 := by linarith only [he]
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hp.ne'))

private theorem successor_arc_end_ne {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) : x ≠ y := by
  intro h
  have hh := hf (f.source.trans (h.trans f.target.symm))
  have h0 := congrArg Subtype.val hh
  change (0:ℝ) = 1 at h0
  norm_num at h0

private theorem ClosedDiskCrosscutSides.exists_oriented {D : JordanDisk} {P Inner : Set Plane}
    (S : ClosedDiskCrosscutSides D P) (hI : IsConnected Inner)
    (hI' : Inner ⊆ D.closedDisk \ P) :
    ∃ T : ClosedDiskCrosscutSides D P, Inner ⊆ T.first.closedDisk \ P := by
  rcases S.awaySide_eq_either hI hI' with ⟨h,_⟩ | ⟨h,_⟩
  · exact ⟨S,h⟩
  · exact ⟨S.swapAdlerNamed,h⟩

private theorem successor_vertex_of_boundary_closure_off_boundary_path
    {G : FiniteMultigraph} {d : LocalDrawing G} (p : GraphPath G)
    (J : EmbeddedJordanCycle d) {x : Plane}
    (hxJ : x ∈ J.disk.boundary)
    (hxC : x ∈ closure (d.pathImage p \ J.disk.boundary)) :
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
  have hsub : d.pathImage p \ J.disk.boundary ⊆ X := by
    rintro z ⟨hz,hout⟩
    rcases hz with hz|hz
    · exact Or.inl hz
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨hE,hI⟩ := mem_iUnion.mp he
      have hn : e ∉ J.cycle.edgeSet := by
        intro he
        have hB : z ∈ J.disk.boundary := J.image_eq_boundary ▸
          Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,hI⟩⟩)
        exact hout hB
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

private theorem successor_lower_open_avoided {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G)
    (inner h o : Fin n) (hi : inner.val = 0) (ho : o.val+1=n) (hho : h.val < o.val)
    (htight : TightCycles C) (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ a, D.drawing.vertexPoint (L.path a).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle o).disk.closedDisk)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image D.drawing) (C.circle o).disk)
    (hBefore : ∀ k : Fin n, k.val < h.val → W ∩ (C.circle k).disk.boundary = ∅) :
    Disjoint W (C.circle h).disk.openDisk := by
  by_cases hh : h.val = 0
  · exact disjoint_iff_inter_eq_empty.mpr
      (convex_no_zero_chords_on_segments C L htight hlocal h o hh hends W hW)
  · apply disjoint_left.mpr
    intro z hzW hzD
    let j : Fin n := ⟨h.val-1,by have := h.isLt; omega⟩
    have hj : j.val+1=h.val := by change h.val-1+1=h.val; omega
    let V := connectedComponentIn (W ∩ (C.circle h).disk.openDisk) z
    have hV : V ∈ diskChords W (C.circle h).disk := ⟨z,⟨hzW,hzD⟩,rfl⟩
    obtain ⟨u,huV,huJ⟩ := convex_per_chord_preceding_contact C L htight hlocal o h j hho.le
      hj hends hW hV
    have huW := (connectedComponentIn_subset _ _ huV).1
    have hbad : u ∈ W ∩ (C.circle j).disk.boundary := ⟨huW,huJ⟩
    rw [hBefore j (by omega)] at hbad
    exact hbad

set_option maxHeartbeats 1500000 in
/-- The exact convex successor for any cheap linkage. Boundary-only fringe
is clipped geometrically, and the paid bridge forces a different linkage. -/
theorem convex_successor_actual
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G) (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ o : Fin n, o.val + 1 = n → ∀ a,
      D.drawing.vertexPoint (L.path a).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle o).disk.closedDisk)
    (hcheap : CheapestPairedLinkage C L) :
    ConvexSuccessor C L := by
  intro inner o hi ho W hW h hho hTop hBefore
  let j : Fin n := ⟨h.val+1,by have := o.isLt; omega⟩
  have hj : j.val = h.val + 1 := rfl
  have hjO : j.val ≤ o.val := by omega
  have hhj : h.val < j.val := by omega
  let A := (C.circle h).disk
  let B := (C.circle j).disk
  let O := (C.circle o).disk
  let I := (C.circle inner).disk.openDisk
  have hoPos : 0 < o.val := by omega
  have hjPos : 0 < j.val := by omega
  have hAB : A.closedDisk ⊆ B.openDisk := C.nesting h j hhj
  have hAO : A.closedDisk ⊆ O.openDisk := C.nesting h o hho
  have hOc : O.openDisk ⊆ O.closedDisk := by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩
  have hBO : B.openDisk ⊆ O.openDisk := by
    by_cases he : j = o
    · change (C.circle j).disk.openDisk ⊆ (C.circle o).disk.openDisk
      rw [he]
    · exact (show B.openDisk ⊆ B.closedDisk from by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩).trans
        (C.nesting j o (lt_of_le_of_ne hjO (fun he' => he (Fin.ext he'))))
  have hShape := convex_actual_chord_shape C L htight hlocal hends hcheap
  have hWO : W ⊆ L.image D.drawing ∩ O.closedDisk := by
    obtain ⟨w,_,rfl⟩ := hW
    exact connectedComponentIn_subset _ _
  have hTopO : (W ∩ O.openDisk).Nonempty := by
    obtain ⟨z,hzw,hzA⟩ := hTop
    change z ∈ A.boundary at hzA
    rw [A.boundary_eq_closed_sdiff_open] at hzA
    exact ⟨z,hzw,hAO hzA.1⟩
  have hTopB : (W ∩ B.openDisk).Nonempty := by
    obtain ⟨z,hzw,hzA⟩ := hTop
    change z ∈ A.boundary at hzA
    rw [A.boundary_eq_closed_sdiff_open] at hzA
    exact ⟨z,hzw,hAB hzA.1⟩
  have hAavoid := successor_lower_open_avoided C L inner h o hi ho hho htight hlocal
    (hends o ho) hW hBefore
  obtain ⟨x,y,f,hf,hRange,hx,hy⟩ :=
    (L.diskSegment_boundary_or_true_arc D.drawing O hlocal (hends o ho) hW).resolve_left (fun hbd => by
      obtain ⟨z,hzW,hzO⟩ := hTopO
      have hb := hbd hzW
      rw [O.boundary_eq_closed_sdiff_open] at hb
      exact hb.2 hzO)
  have hxO : x ∉ O.openDisk := by
    rw [O.boundary_eq_closed_sdiff_open] at hx
    exact hx.2
  have hyO : y ∉ O.openDisk := by
    rw [O.boundary_eq_closed_sdiff_open] at hy
    exact hy.2
  obtain ⟨c,d,hcd,hOI⟩ := linkage_open_trace_eq_Ioo_of_unique f hf O hxO hyO
    (hRange.symm ▸ (hShape o ho W hW o hoPos).1) (hRange.symm ▸ hTopO)
  have hxB : x ∉ B.openDisk := fun h => hxO (hBO h)
  have hyB : y ∉ B.openDisk := fun h => hyO (hBO h)
  obtain ⟨a,b,hab,hBI⟩ := linkage_open_trace_eq_Ioo_of_unique f hf B hxB hyB
    (hRange.symm ▸ (hShape o ho W hW j hjPos).1) (hRange.symm ▸ hTopB)
  let W₀ := f '' Icc c d
  let P := f '' Icc a b
  let fw := f.subpath c d
  let fp := f.subpath a b
  have hfwR : range fw = W₀ := f.range_subpath_of_le c d hcd.le
  have hfw : Function.Injective fw := successor_subpath_inj f hf hcd
  have hfpR : range fp = P := f.range_subpath_of_le a b hab.le
  have hfp : Function.Injective fp := successor_subpath_inj f hf hab
  have hAnchors (J : JordanDisk) (u v : UnitInterval) (huv : u < v)
      (hJ : f ⁻¹' J.openDisk = Ioo u v) :
      f u ∈ J.boundary ∧ f v ∈ J.boundary ∧
        f u ∈ closure (f '' Ioo u v) ∧ f v ∈ closure (f '' Ioo u v) := by
    have hEq : Icc u v = closure (Ioo u v) := (closure_Ioo huv.ne).symm
    have huc : f u ∈ closure (f '' Ioo u v) :=
      image_closure_subset_closure_image f.continuous ⟨u,hEq ▸ left_mem_Icc.mpr huv.le,rfl⟩
    have hvc : f v ∈ closure (f '' Ioo u v) :=
      image_closure_subset_closure_image f.continuous ⟨v,hEq ▸ right_mem_Icc.mpr huv.le,rfl⟩
    have hsub : f '' Ioo u v ⊆ J.openDisk := by
      rintro _ ⟨t,ht,rfl⟩
      change t ∈ f ⁻¹' J.openDisk
      rwa [hJ]
    have hcl : closure (f '' Ioo u v) ⊆ J.closedDisk := by
      rw [← J.closure_openDisk]
      exact closure_mono hsub
    refine ⟨?_,?_,huc,hvc⟩
    · rw [J.boundary_eq_closed_sdiff_open]
      exact ⟨hcl huc,fun h => lt_irrefl u (show u ∈ Ioo u v from hJ ▸ h).1⟩
    · rw [J.boundary_eq_closed_sdiff_open]
      exact ⟨hcl hvc,fun h => lt_irrefl v (show v ∈ Ioo u v from hJ ▸ h).2⟩
  obtain ⟨hpaB,hpbB,haCl,hbCl⟩ := hAnchors B a b hab hBI
  obtain ⟨hpcO,hpdO,_,_⟩ := hAnchors O c d hcd hOI
  have hProper (J : JordanDisk) (u v : UnitInterval) (hJ : f ⁻¹' J.openDisk = Ioo u v) :
      (f '' Icc u v) \ {f u,f v} ⊆ J.openDisk := by
    rintro _ ⟨⟨t,ht,rfl⟩,hn⟩
    have ht0 : u < t := lt_of_le_of_ne ht.1 (fun h => hn (Or.inl (congrArg f h.symm)))
    have ht1 : t < v := lt_of_le_of_ne ht.2 (fun h => hn (Or.inr (congrArg f h)))
    exact (show t ∈ f ⁻¹' J.openDisk from hJ.symm ▸ ⟨ht0,ht1⟩)
  have hPP : P \ {f a,f b} ⊆ B.openDisk := hProper B a b hBI
  have hWproper : W₀ \ {f c,f d} ⊆ O.openDisk := hProper O c d hOI
  have hPW : P ⊆ W := by rw [← hRange]; rintro _ ⟨t,_,rfl⟩; exact ⟨t,rfl⟩
  have hW₀W : W₀ ⊆ W := by rw [← hRange]; rintro _ ⟨t,_,rfl⟩; exact ⟨t,rfl⟩
  have hPcore : P ⊆ W₀ := by
    have hsub : f '' Ioo a b ⊆ W₀ := by
      rintro _ ⟨t,ht,rfl⟩
      have hB' : f t ∈ B.openDisk := by
        change t ∈ f ⁻¹' B.openDisk
        rwa [hBI]
      have hO' : t ∈ Ioo c d := hOI ▸ hBO hB'
      exact ⟨t,Ioo_subset_Icc_self hO',rfl⟩
    have hc : IsClosed W₀ := (isCompact_Icc.image f.continuous).isClosed
    change f '' Icc a b ⊆ W₀
    rw [← closure_Ioo hab.ne]
    exact (image_closure_subset_closure_image f.continuous).trans (closure_minimal hsub hc)
  have hBP : W ∩ B.openDisk ⊆ P := by
    rintro z ⟨hzw,hzb⟩
    rw [← hRange] at hzw
    obtain ⟨t,rfl⟩ := hzw
    exact ⟨t,Ioo_subset_Icc_self (hBI ▸ hzb),rfl⟩
  have hPnonempty : (P ∩ B.openDisk).Nonempty := by
    obtain ⟨z,hz⟩ := hTopB
    exact ⟨z,hBP hz,hz.2⟩
  have hPA : P ∩ B.boundary = {f a,f b} := by
    ext z
    constructor
    · rintro ⟨hzP,hzB⟩
      by_contra hn
      have hzBo := hPP ⟨hzP,hn⟩
      rw [B.boundary_eq_closed_sdiff_open] at hzB
      exact hzB.2 hzBo
    · rintro (rfl | rfl)
      · exact ⟨⟨a,left_mem_Icc.mpr hab.le,rfl⟩,hpaB⟩
      · exact ⟨⟨b,right_mem_Icc.mpr hab.le,rfl⟩,hpbB⟩
  have hArcW := Path.q23_schoenflies_isArcBetween fw hfw
  rw [hfwR] at hArcW
  obtain ⟨S⟩ := O.exists_closedCrosscutSides W₀ (f c) (f d) hpcO hpdO
    (successor_arc_end_ne fw hfw) hArcW hWproper
  have hArcP := Path.q23_schoenflies_isArcBetween fp hfp
  rw [hfpR] at hArcP
  obtain ⟨T⟩ := B.exists_closedCrosscutSides P (f a) (f b) hpaB hpbB
    (successor_arc_end_ne fp hfp) hArcP hPP
  have hAI : A.openDisk ⊆ B.openDisk := by
    intro z hz
    obtain ⟨v,hv,he⟩ := hz
    exact hAB (show z ∈ A.closedDisk from ⟨v,he⟩)
  have hIA (z : Plane) (hz : z ∈ A.openDisk) : z ∉ W :=
    fun h => Set.disjoint_left.mp hAavoid h hz
  have hIO : A.openDisk ⊆ O.closedDisk \ W₀ := fun z hz => ⟨hOc (hBO (hAI hz)),fun h => hIA z hz (hW₀W h)⟩
  have hIB : A.openDisk ⊆ B.closedDisk \ P := by
    intro z hz
    exact ⟨by obtain ⟨u,_,hu⟩ := hAI hz; exact ⟨u,hu⟩,
      fun h => hIA z hz (hPW h)⟩
  obtain ⟨S,hSI⟩ := S.exists_oriented A.openDisk_isConnected hIO
  obtain ⟨T,hTI⟩ := T.exists_oriented A.openDisk_isConnected hIB
  obtain ⟨z,hzA⟩ := A.openDisk_isConnected.nonempty
  have hAway := nested_crosscut_away_closedDisk_subset S T hBO hPcore
    (fun _ h => hBP ⟨hW₀W h.1,h.2⟩) hPnonempty (hAI hzA)
    (hSI hzA) (hTI hzA)
  obtain ⟨k,v,hv,hWV⟩ := L.diskSegment_of_single_path D.drawing O hlocal hW
  have hWs : W ⊆ D.drawing.pathImage (L.path k) := by
    rw [hWV]
    exact (connectedComponentIn_subset _ _).trans inter_subset_left
  have hStrictB : f '' Ioo a b ⊆ D.drawing.pathImage (L.path k) \ B.boundary := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨hWs (hRange ▸ ⟨t,rfl⟩),?_⟩
    intro hb
    rw [B.boundary_eq_closed_sdiff_open] at hb
    apply hb.2
    change t ∈ f ⁻¹' B.openDisk
    rwa [hBI]
  obtain ⟨p,hpL,hpC,hpa⟩ := successor_vertex_of_boundary_closure_off_boundary_path
    (L.path k) (C.circle j) hpaB (closure_mono hStrictB haCl)
  obtain ⟨q,hqL,hqC,hqb⟩ := successor_vertex_of_boundary_closure_off_boundary_path
    (L.path k) (C.circle j) hpbB (closure_mono hStrictB hbCl)
  have hpq : p ≠ q := by
    intro he
    subst q
    exact hab.ne (hf (hpa.symm.trans hqb))
  have hPA' : P ∩ B.boundary = {D.drawing.vertexPoint p,D.drawing.vertexPoint q} := by rw [hpa,hqb]; exact hPA
  obtain ⟨Q,hQs,hQf,hQpos,hQV,hQE,hQaway⟩ :=
    T.exists_away_graph_boundary_arc (C.circle j) hpC hqC hpq hPA'
  have hQbound : D.drawing.pathImage Q ⊆ B.boundary := by
    rw [← (C.circle j).image_eq_boundary]
    rintro w (⟨v,hv,he⟩ | hw)
    · exact Or.inl ⟨v,hQV hv,he⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hw
      obtain ⟨heQ,hz⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hQE heQ,hz⟩⟩)
  have hOff : P \ {D.drawing.vertexPoint Q.start,D.drawing.vertexPoint Q.finish} ⊆ B.boundaryᶜ := by
    rw [hQs,hQf,hpa,hqb]
    intro z hz hb
    rw [B.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 (hPP hz)
  have hNative : Schoenflies.IsArcBetween (F ⁻¹' P)
      (F.symm (D.drawing.vertexPoint Q.start)) (F.symm (D.drawing.vertexPoint Q.finish)) := by
    rw [hQs,hQf,hpa,hqb]
    exact hArcP
  obtain ⟨t,ht,v,hvQ,hvL⟩ := CheapestPairedLinkage.free_base_bridge_hits_other_path C L hcheap
    k j hlocal Q hQpos hQE (hQs.symm ▸ hpL) (hQf.symm ▸ hqL)
    (fun he => hpq (hQs.symm.trans (he.trans hQf))) (hQs.symm ▸ hpC) (hQf.symm ▸ hqC)
    P (hPW.trans hWs) hNative hOff
  let w := D.drawing.vertexPoint v
  have hwQ : w ∈ D.drawing.pathImage Q := Or.inl ⟨v,hvQ,rfl⟩
  have hwB : w ∈ B.boundary := hQbound hwQ
  have hwL' : w ∈ D.drawing.pathImage (L.path t) := Or.inl ⟨v,hvL,rfl⟩
  have hwL : w ∈ L.image D.drawing := mem_iUnion.mpr ⟨t,hwL'⟩
  have hwNW : w ∉ W := fun h => Set.disjoint_left.mp
    (L.pathImage_disjoint D.drawing (i := k) (j := t) (Ne.symm ht)) (hWs h) hwL'
  have hwO : w ∈ O.closedDisk := by
    have hB' : w ∈ B.closedDisk := by rw [B.boundary_eq_closed_sdiff_open] at hwB; exact hwB.1
    by_cases he : j = o
    · change w ∈ (C.circle o).disk.closedDisk
      rw [← he]
      exact hB'
    · exact hOc (C.nesting j o (lt_of_le_of_ne hjO (fun h => he (Fin.ext h))) hB')
  let V := connectedComponentIn (L.image D.drawing ∩ O.closedDisk) w
  have hwV : w ∈ V := mem_connectedComponentIn ⟨hwL,hwO⟩
  have hV : V ∈ diskSegments (L.image D.drawing) O := ⟨w,⟨hwL,hwO⟩,rfl⟩
  have hVW : V ≠ W := fun h => hwNW (h ▸ hwV)
  have hDisVW := distinct_diskSegments_disjoint L D.drawing O hV hW hVW
  have hVsub : V ⊆ O.closedDisk \ W := by
    intro u hu
    exact ⟨(connectedComponentIn_subset _ _ hu).2,fun huW =>
      Set.disjoint_left.mp hDisVW hu huW⟩
  have hVconn : IsConnected V := isConnected_connectedComponentIn_iff.mpr ⟨hwL,hwO⟩
  have hwAway : w ∈ S.second.closedDisk := hAway (hQaway hwQ)
  have hVsub₀ : V ⊆ O.closedDisk \ W₀ := fun u hu => ⟨(hVsub hu).1,fun h => (hVsub hu).2 (hW₀W h)⟩
  have hVside := connected_segment_contained_in_crosscut_away S hVconn hVsub₀
    ⟨w,hwV,hwAway⟩ A.openDisk_isConnected hSI (closure_mono (hSI.trans sdiff_subset) |>.trans
      (le_of_eq S.first.closedDisk_isClosed.closure_eq))
  have hDisA : Disjoint V A.closedDisk := by
    rw [← A.closure_openDisk]
    exact hVside.2
  have hIC : I ⊆ A.openDisk := by
    change (C.circle inner).disk.openDisk ⊆ (C.circle h).disk.openDisk
    by_cases he : inner = h
    · exact he ▸ Subset.rfl
    · exact (show (C.circle inner).disk.openDisk ⊆ (C.circle inner).disk.closedDisk from by
        rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩).trans
        (C.nesting inner h (by
          have hn : inner.val ≠ h.val := fun h => he (Fin.ext h)
          omega))
  have hIInner : I ⊆ S.first.closedDisk \ W₀ := hIC.trans hSI
  have hWsub₀ : O.closedDisk \ W ⊆ O.closedDisk \ W₀ :=
    fun u hu => ⟨hu.1,fun h => hu.2 (hW₀W h)⟩
  have hwComp : connectedComponentIn (O.closedDisk \ W) w ⊆ S.second.closedDisk \ W₀ := by
    rw [← S.second_component w ⟨hwAway,(hVsub₀ hwV).2⟩]
    exact connectedComponentIn_mono w hWsub₀
  have hDisI : Disjoint (connectedComponentIn (O.closedDisk \ W) w) I := by
    apply Set.disjoint_left.mpr
    intro u hu hi
    have hu' := hwComp hu
    exact hu'.2 (S.closed_inter ▸ ⟨(hIInner hi).1,hu'.1⟩)
  have hActual : V ⊆ awaySide O.closedDisk W I := by
    have hComp := hVconn.isPreconnected.subset_connectedComponentIn hwV hVsub
    intro u hu
    unfold awaySide
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hVsub hwV,
      mem_iUnion.mpr ⟨hDisI,subset_closure (hComp hu)⟩⟩⟩
  refine ⟨V,hV,hVW,hActual,j,hj,⟨w,hwV,hwB⟩,?_⟩
  intro k hk
  have hkd : (C.circle k).disk.boundary ⊆ A.closedDisk := by
    have hk' : k.val ≤ h.val := by omega
    have hDisk : (C.circle k).disk.closedDisk ⊆ A.closedDisk := by
      by_cases he : k = h
      · exact he ▸ Subset.rfl
      · exact (C.nesting k h (lt_of_le_of_ne hk' (fun h => he (Fin.ext h)))).trans
          (by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩)
    intro z hz
    rw [(C.circle k).disk.boundary_eq_closed_sdiff_open] at hz
    exact hDisk hz.1
  exact disjoint_iff_inter_eq_empty.mp (hDisA.mono_right hkd)

#print axioms convex_successor_actual
end Q23.Repair
