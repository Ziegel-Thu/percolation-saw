import RepairPositiveRiverInnerShoulder
import RepairPositiveRiverMiddleContactEdges

open Set
namespace Q23.Repair

structure PositiveRiverInnerShoulderBy {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    (B : PositiveRiverBilateral ha cut) (σ : Fin cut.count ≃ Fin cut.count) where
  contact : ∀ i : Fin cut.count, AnnularPhysicalContact R.toWeakRailedAnnulus
    (R.toWeakRailedAnnulus.trimInnerIndex (8*tau N+10) (combing_route_fit N a ha)) (B.chosen i)
  path : Fin cut.count → GraphPath G
  start : ∀ i, (path i).start = (R.rail (B.chosen i)).vertex (contact i).hi
  finish : ∀ i, (path i).finish = (B.innerPath (σ i)).finish
  localEdges : ∀ i, (path i).edgeSet ⊆ A.drawing.localEdges
  disjoint : ∀ i j, i ≠ j → Disjoint (path i).vertexSet (path j).vertexSet
  proper : ∀ i, A.drawing.pathInterior (path i) ⊆ openAnnulus
    (R.circle (R.toWeakRailedAnnulus.trimInnerIndex (8*tau N+10) (combing_route_fit N a ha))).disk
    (R.circle ⟨a-4*tau N-6,by omega⟩).disk

structure PositiveRiverProperBy {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    (B : PositiveRiverBilateral ha cut) (σ : Fin cut.count ≃ Fin cut.count) where
  path : Fin cut.count → GraphPath G
  start_eq : ∀ i, (path i).start = (B.outerPath i).finish
  finish_eq : ∀ i, (path i).finish = (B.innerPath (σ i)).finish
  pair_disjoint : ∀ i j, i ≠ j → Disjoint (path i).vertexSet (path j).vertexSet
  localEdges : ∀ i, (path i).edgeSet ⊆ A.drawing.localEdges
  proper : ∀ i, A.drawing.pathInterior (path i) ⊆ openAnnulus
    (R.circle ⟨4*tau N+5,by omega⟩).disk (R.circle ⟨a-4*tau N-6,by omega⟩).disk
  central_trace : ∀ i, A.drawing.pathImage (path i) ∩
      R.toWeakRailedAnnulus.trimOpen (8*tau N+10) (combing_route_fit N a ha) =
    A.drawing.pathImage (R.rail (B.chosen i)) ∩
      R.toWeakRailedAnnulus.trimOpen (8*tau N+10) (combing_route_fit N a ha)

theorem PositiveRiverInnerShoulderBy.proper_bridges {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    {B : PositiveRiverBilateral ha cut} {σ : Fin cut.count ≃ Fin cut.count}
    (K : PositiveRiverInnerShoulderBy B σ) : Nonempty (PositiveRiverProperBy B σ) := by
  classical
  let c : Fin a := ⟨4*tau N+5,by omega⟩
  let d : Fin a := ⟨a-4*tau N-6,by omega⟩
  let f := R.toWeakRailedAnnulus.trimInnerIndex (8*tau N+10) (combing_route_fit N a ha)
  let m := R.toWeakRailedAnnulus.trimOuterIndex (8*tau N+10) (combing_route_fit N a ha)
  have hcf : c.val < f.val := by dsimp [c,f,WeakRailedAnnulus.trimInnerIndex]; omega
  have hfd : f.val < d.val := by dsimp [f,d,WeakRailedAnnulus.trimInnerIndex]; omega
  have hcm : c.val < m.val := by dsimp [c,m,WeakRailedAnnulus.trimOuterIndex]; omega
  have hfa : f.val+1 < a := by dsimp [f,WeakRailedAnnulus.trimInnerIndex]; omega
  let X (i : Fin cut.count) := Classical.choice
    (positiveRiver_clipped_rail_exists R (B.chosen i) c f hcf)
  have hstart (i : Fin cut.count) : (X i).P.start = (B.outerPath i).finish := by
    obtain ⟨u,v,_,hq,_,hv,_,hmax⟩ := B.outer.rail_endpoints (B.chosen i)
    have he : (⟨(2*tau N+4)+(2*tau N+2)-1,by omega⟩ : Fin a) = c :=
      Fin.ext (by dsimp [c]; omega)
    rw [he] at hv hmax
    have hv' : (X i).lo = v := Fin.ext
      (le_antisymm (hmax _ (X i).lo_to_c) ((X i).lo_last _ hv))
    exact (X i).start_eq.trans ((congrArg _ hv').trans (hq.symm.trans (B.outer_finishes i).symm))
  have hfinish (i : Fin cut.count) : (K.path i).finish ∈ (R.circle d).cycle.vertexSet := by
    obtain ⟨u,v,hQ,_,hu,_,_,_⟩ := B.inner.rail_endpoints (B.perm (σ i))
    have he : (⟨a-(2*tau N+4)-(2*tau N+2),by omega⟩ : Fin a) = d :=
      Fin.ext (by dsimp [d]; omega)
    rw [he] at hu
    rw [K.finish,B.inner_finishes,hQ]
    exact hu
  have hstartB (i : Fin cut.count) : A.drawing.vertexPoint (K.path i).start ∈
      (R.circle f).disk.boundary := (R.circle f).mem_boundary_iff_vertex _ |>.mpr
        ((K.start i).symm ▸ (K.contact i).hi_row)
  have hfinishB (i : Fin cut.count) : A.drawing.vertexPoint (K.path i).finish ∈
      (R.circle d).disk.boundary := (R.circle d).mem_boundary_iff_vertex _ |>.mpr (hfinish i)
  have hKinside (i : Fin cut.count) :
      A.drawing.pathImage (K.path i) \ {A.drawing.vertexPoint (K.path i).start} ⊆
        (R.circle f).disk.openDisk := by
    intro p hp
    by_cases hpf : p = A.drawing.vertexPoint (K.path i).finish
    · have h := hfinishB i
      rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at h
      exact hpf.symm ▸ R.nested f d hfd h.1
    · exact (K.proper i ⟨hp.1,fun h => h.elim hp.2 hpf⟩).1
  have hKclosed (i : Fin cut.count) : A.drawing.pathImage (K.path i) ⊆
      (R.circle f).disk.closedDisk := by
    intro p hp
    by_cases hps : p = A.drawing.vertexPoint (K.path i).start
    · have h := hstartB i
      rw [(R.circle f).disk.boundary_eq_closed_sdiff_open] at h
      exact hps.symm ▸ h.1
    · exact combing_openDisk_subset_closedDisk _ (hKinside i ⟨hp,hps⟩)
  have hKoutside (i : Fin cut.count) :
      A.drawing.pathImage (K.path i) \ {A.drawing.vertexPoint (K.path i).finish} ⊆
        (R.circle d).disk.closedDiskᶜ := by
    intro p hp
    by_cases hps : p = A.drawing.vertexPoint (K.path i).start
    · have h := hstartB i
      rw [(R.circle f).disk.boundary_eq_closed_sdiff_open] at h
      exact fun hh => h.2 (R.nested f d hfd (hps ▸ hh))
    · exact (K.proper i ⟨hp.1,fun h => h.elim hps hp.2⟩).2
  have hM (i : Fin cut.count) : ∃ P : GraphPath G,
      P.start = (X i).P.start ∧ P.finish = (K.path i).start ∧
      P.vertexSet ⊆ (R.rail (B.chosen i)).vertexSet ∧
      A.drawing.pathImage P = A.drawing.pathImage (X i).P ∪
        A.drawing.pathImage (K.contact i).arc.path ∧
      A.drawing.pathImage P ⊆ closedAnnulus (R.circle c).disk (R.circle f).disk ∧
      A.drawing.pathImage P \ {A.drawing.vertexPoint P.start} ⊆ (R.circle c).disk.openDisk ∧
      P.edgeSet ⊆ A.drawing.localEdges := by
    obtain ⟨P,hs,hf,hv,hi,hcl,hop,hE⟩ := (X i).extend_through_inner_contact_edges (K.contact i) hcf
    exact ⟨P,hs,hf.trans (K.start i).symm,hv,hi,hcl,hop,hE.trans (R.rail_edges_local _)⟩
  choose M hM using hM
  have hIntersection (i j : Fin cut.count) :
      (M i).vertexSet ∩ (K.path j).vertexSet ⊆ {(K.path j).start} := by
    intro v hv
    change v = (K.path j).start
    by_contra hne
    have hx : A.drawing.vertexPoint v ∈ A.drawing.pathImage (M i) :=
      Or.inl ⟨v,hv.1,rfl⟩
    have hy : A.drawing.vertexPoint v ∈ A.drawing.pathImage (K.path j) :=
      Or.inl ⟨v,hv.2,rfl⟩
    exact ((hM i).2.2.2.2.1 hx).2 (hKinside j ⟨hy,fun h => hne (A.drawing.vertex_injective h)⟩)
  have hWhole (i : Fin cut.count) : ∃ P : GraphPath G, P.start = (M i).start ∧
      P.finish = (K.path i).finish ∧ P.vertexSet = (M i).vertexSet ∪ (K.path i).vertexSet ∧
      A.drawing.pathImage P = A.drawing.pathImage (M i) ∪ A.drawing.pathImage (K.path i) ∧
      P.edgeSet ⊆ A.drawing.localEdges := by
    have hJ := (hM i).2.1
    have hI : (M i).vertexSet ∩ (K.path i).vertexSet = {(M i).finish} := by
      apply subset_antisymm
      · rw [hJ]; exact hIntersection i i
      · intro v hv
        have he : v = (M i).finish := hv
        subst v
        exact ⟨⟨Fin.last _,rfl⟩,hJ.symm ▸ ⟨0,rfl⟩⟩
    obtain ⟨P,_,hs,hf,hv,he⟩ := graphPath_concat_exists (M i) (K.path i) hJ hI
    refine ⟨P,hs,hf,hv,A.drawing.pathImage_of_exact_union _ _ _ hv he,?_⟩
    rw [he]
    exact union_subset (hM i).2.2.2.2.2.2 (K.localEdges i)
  choose P hP using hWhole
  refine ⟨⟨P,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun i => (hP i).1.trans ((hM i).1.trans (hstart i))
  · exact fun i => (hP i).2.1.trans (K.finish i)
  · intro i j hij
    apply disjoint_left.mpr
    intro v hv hw
    rw [(hP i).2.2.1] at hv
    rw [(hP j).2.2.1] at hw
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact disjoint_left.mp (R.rails_disjoint _ _ (B.chosen.injective.ne hij))
        ((hM i).2.2.1 hv) ((hM j).2.2.1 hw)
    · have he : v = (K.path j).start := hIntersection i j ⟨hv,hw⟩
      exact disjoint_left.mp (R.rails_disjoint _ _ (B.chosen.injective.ne hij))
        ((hM i).2.2.1 hv) ⟨(K.contact j).hi, (K.start j).symm.trans he.symm⟩
    · have he : v = (K.path i).start := hIntersection j i ⟨hw,hv⟩
      exact disjoint_left.mp (R.rails_disjoint _ _ (B.chosen.injective.ne hij))
        ⟨(K.contact i).hi, (K.start i).symm.trans he.symm⟩ ((hM j).2.2.1 hw)
    · exact disjoint_left.mp (K.disjoint i j hij) hv hw
  · exact fun i => (hP i).2.2.2.2
  · intro i p hp
    have hhp := hp.1
    rw [(hP i).2.2.2.1] at hhp
    rcases hhp with hx | hy
    · exact ⟨(hM i).2.2.2.2.2.1 ⟨hx,fun h => hp.2 (Or.inl (h.trans
        (congrArg A.drawing.vertexPoint (hP i).1.symm)))⟩,
        fun h => ((hM i).2.2.2.2.1 hx).2 (R.nested f d hfd h)⟩
    · exact ⟨R.nested c f hcf (hKclosed i hy),hKoutside i
        ⟨hy,fun h => hp.2 (Or.inr (h.trans (congrArg A.drawing.vertexPoint (hP i).2.1.symm)))⟩⟩
  · intro i
    rw [(hP i).2.2.2.1,(hM i).2.2.2.1]
    change ((A.drawing.pathImage (X i).P ∪ A.drawing.pathImage (K.contact i).arc.path) ∪
      A.drawing.pathImage (K.path i)) ∩ openAnnulus (R.circle m).disk (R.circle f).disk = _
    rw [union_inter_distrib_right,union_inter_distrib_right]
    have hnil (L : Set Plane) (hL : L ⊆ (R.circle f).disk.closedDisk) :
        L ∩ openAnnulus (R.circle m).disk (R.circle f).disk = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun p hp => hp.2.2 (hL hp.1))
    rw [hnil _ (hKclosed i),hnil (A.drawing.pathImage (K.contact i).arc.path) ?_,union_empty,union_empty]
    · exact (X i).trace_to_inner_rim m hcm hfa
    · intro p hp
      rw [(K.contact i).image_exact,(R.circle f).image_eq_boundary] at hp
      have hh := hp.2
      rw [(R.circle f).disk.boundary_eq_closed_sdiff_open] at hh
      exact hh.1

end Q23.Repair
#print axioms Q23.Repair.PositiveRiverInnerShoulderBy.proper_bridges
