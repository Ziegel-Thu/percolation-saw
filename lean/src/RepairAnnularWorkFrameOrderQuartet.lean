import RepairAnnularWorkFrameOrderPrefixes

open Set
namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph} {a s : ℕ} {D : LocalAnnulusEmbedding G}
variable (R : RailedAnnulus D a s)

private theorem arc_endpoint_start (p : GraphPath G) : p.start ∈ p.vertexSet := ⟨0,rfl⟩
private theorem arc_endpoint_end (p : GraphPath G) : p.finish ∈ p.vertexSet := ⟨Fin.last _,rfl⟩

/-- Actual anchored circular alternation of four original rail labels
propagates from the outer boundary to an arbitrary strictly nested row.
The two cycle presentations can be rotated/reversed, but their exact
physical vertex and edge supports, and contacts, are fixed. -/
theorem work_anchored_quartet_order (r : Fin a) (t u v w : Fin s) (hr : 0 < r.val)
    (htu : t ≠ u) (hvw : v ≠ w) (htv : t ≠ v) (htw : t ≠ w)
    (huv : u ≠ v) (huw : u ≠ w)
    (O I : GraphCycle G)
    (hOv : O.vertexSet = (R.circle R.workOuterRow).cycle.vertexSet)
    (hOe : O.edgeSet = (R.circle R.workOuterRow).cycle.edgeSet)
    (hIv : I.vertexSet = (R.circle r).cycle.vertexSet)
    (hIe : I.edgeSet = (R.circle r).cycle.edgeSet)
    (z a b c : Fin O.length) (z' a' b' c' : Fin I.length)
    (hz : z.val = 0) (hzb : z < b) (hba : b < a) (hac : a < c)
    (hz' : z'.val = 0) (hza' : z' < a') (hzb' : z' < b') (hzc' : z' < c')
    (ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')
    (Oz : O.vertex z = (R.rail t).start) (Oa : O.vertex a = (R.rail u).start)
    (Ob : O.vertex b = (R.rail v).start) (Oc : O.vertex c = (R.rail w).start)
    (Iz : I.vertex z' = (R.workFirstPrefix r t).path.finish)
    (Ia : I.vertex a' = (R.workFirstPrefix r u).path.finish)
    (Ib : I.vertex b' = (R.workFirstPrefix r v).path.finish)
    (Ic : I.vertex c' = (R.workFirstPrefix r w).path.finish) :
    contactBetween b' a' c' := by
  by_contra hn
  have hinner : ∃ P Q : GraphPath G, P.start = I.vertex z' ∧ P.finish = I.vertex a' ∧
      Q.start = I.vertex b' ∧ Q.finish = I.vertex c' ∧
      P.vertexSet ⊆ I.vertexSet ∧ P.edgeSet ⊆ I.edgeSet ∧
      Q.vertexSet ⊆ I.vertexSet ∧ Q.edgeSet ⊆ I.edgeSet ∧ Disjoint P.vertexSet Q.vertexSet := by
    rcases lt_or_gt_of_ne hb'c' with h | h
    · exact nonalternating_anchored_cycle_arcs I z' a' b' c' hz' hza' ha'b' ha'c' h hzb' hn
    · obtain ⟨P,Q,hPs,hPt,hQs,hQt,hPv,hPe,hQv,hQe,hd⟩ :=
        nonalternating_anchored_cycle_arcs I z' a' c' b' hz' hza' ha'c' ha'b' h hzc'
          (fun h => hn (Or.symm h))
      obtain ⟨Q',_,hQs',hQt',hV,hE⟩ := graphPath_reverse_exists Q
      exact ⟨P,Q',hPs,hPt,hQs'.trans hQt,hQt'.trans hQs,hPv,hPe,hV.symm ▸ hQv,hE.symm ▸ hQe,
        hV.symm ▸ hd⟩
  obtain ⟨P,Q,hPs,hPt,hQs,hQt,hPv,hPe,hQv,hQe,hd⟩ := hinner
  have pS := hPs.trans Iz
  have pT := hPt.trans Ia
  have qS := hQs.trans Ib
  have qT := hQt.trans Ic
  obtain ⟨p,q,hps,hpt,hqs,hqt,hpl,hql,hpe,hqe,hpi,hqc,hdis⟩ :=
    R.workQuartet_routes r t u v w hr htu hvw htv htw huv huw P Q
      (hIv ▸ hPv) (hIe ▸ hPe) (hIv ▸ hQv) (hIe ▸ hQe) pS pT qS qT hd
      (fun h => Set.disjoint_left.mp hd h (qS ▸ arc_endpoint_start Q))
      (fun h => Set.disjoint_left.mp hd h (qT ▸ arc_endpoint_end Q))
      (fun h => Set.disjoint_left.mp hd (pS ▸ arc_endpoint_start P) h)
      (fun h => Set.disjoint_left.mp hd (pT ▸ arc_endpoint_end P) h)
  obtain ⟨U,V,hU,hV,hUc,hVc,hUd,hVd,hcover,hu,hv⟩ :=
    outer_arcs_of_anchored_alternation D.drawing O (hOe.symm ▸ (R.circle R.workOuterRow).edges_local)
      z b a c hz hzb hba hac
  have hOb : D.drawing.cycleImage O = D.outer.boundary := by
    unfold LocalDrawing.cycleImage
    rw [hOv,hOe]
    change D.drawing.cycleImage (R.circle R.workOuterRow).cycle = D.outer.boundary
    rw [(R.circle R.workOuterRow).image_eq_boundary,(R.circle R.workOuterRow).disk.boundary_eq_frontier,
      D.outer.boundary_eq_frontier,← (R.circle R.workOuterRow).disk.interior_closedDisk_eq_openDisk,
      ← D.outer.interior_closedDisk_eq_openDisk,R.outer_boundary R.workOuterRow rfl]
  have hzpt : D.drawing.vertexPoint (O.vertex z) = D.drawing.vertexPoint p.start :=
    congrArg D.drawing.vertexPoint (Oz.trans hps.symm)
  have hapt : D.drawing.vertexPoint (O.vertex a) = D.drawing.vertexPoint p.finish :=
    congrArg D.drawing.vertexPoint (Oa.trans hpt.symm)
  have end_in : {D.drawing.vertexPoint (O.vertex z),D.drawing.vertexPoint (O.vertex a)} ⊆
      D.drawing.pathImage p := by
    rintro x (h | h)
    · exact Or.inl ⟨p.start,arc_endpoint_start p,hzpt.symm.trans h.symm⟩
    · exact Or.inl ⟨p.finish,arc_endpoint_end p,hapt.symm.trans h.symm⟩
  have outer_in (L : Set Plane) (hL : L ⊆ D.outer.boundary)
      (hd : Disjoint L {D.drawing.vertexPoint (O.vertex z),D.drawing.vertexPoint (O.vertex a)}) :
      Disjoint L (D.drawing.pathImage p) := by
    apply Set.disjoint_left.mpr
    intro x hx hp
    by_cases he : x ∈ ({D.drawing.vertexPoint (O.vertex z),D.drawing.vertexPoint (O.vertex a)} : Set Plane)
    · exact Set.disjoint_left.mp hd hx he
    · have hi := hpi (show x ∈ D.drawing.pathInterior p from
        ⟨hp,by rw [← hzpt,← hapt]; exact he⟩)
      have hb := hL hx
      rw [D.outer.boundary_eq_closed_sdiff_open] at hb
      exact hb.2 hi
  have hU' : U ⊆ D.outer.boundary := hOb ▸ hU
  have hV' : V ⊆ D.outer.boundary := hOb ▸ hV
  have hp0 := hps.symm ▸ R.start_on_outer t
  have hp1 := hpt.symm ▸ R.start_on_outer u
  obtain ⟨x,hxq,hxp⟩ := D.drawing.annular_quartet_crossing D.outer p (D.drawing.pathImage q) U V
    hpl hpe hp0 hp1 hpi ((hOb ▸ hcover).trans (union_subset_union subset_rfl end_in))
    hU' hV' hUc hVc (outer_in U hU' hUd) (outer_in V hV' hVd) hqc
    (by obtain ⟨f,_,hf⟩ := D.drawing.drawn_path_arc q hql hqe; rw [← hf]; exact isPreconnected_range f.continuous)
    ⟨_,Or.inl ⟨q.start,arc_endpoint_start q,congrArg D.drawing.vertexPoint (hqs.trans Ob.symm)⟩,hu⟩
    ⟨_,Or.inl ⟨q.finish,arc_endpoint_end q,congrArg D.drawing.vertexPoint (hqt.trans Oc.symm)⟩,hv⟩
  exact Set.disjoint_left.mp hdis hxp hxq

#print axioms work_anchored_quartet_order
end Q23.Repair.AnnularSlit
