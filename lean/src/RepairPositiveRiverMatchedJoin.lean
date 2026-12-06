import RepairPositiveRiverBilateral
import RepairPositiveRiverAssembly
import RepairCombingCutContactBounds
import RepairDrawingPathInclusion

open Set
namespace Q23.Repair

private theorem matched_path_image_union {G : FiniteMultigraph} (D : LocalDrawing G)
    (p q z : GraphPath G) (hv : z.vertexSet = p.vertexSet ∪ q.vertexSet)
    (he : z.edgeSet = p.edgeSet ∪ q.edgeSet) :
    D.pathImage z = D.pathImage p ∪ D.pathImage q := by
  unfold LocalDrawing.pathImage LocalDrawing.graphImage
  rw [hv,he,image_union]
  ext x
  simp only [mem_union,mem_iUnion]
  aesop

private theorem matched_path_edge_endpoints {G : FiniteMultigraph} (P : GraphPath G)
    (e : G.Edge) (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases P.incidence i with h|h
  · exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
  · exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩

private theorem matched_path_edge_has_internal_endpoint {G : FiniteMultigraph} (P : GraphPath G)
    (hP : 2 ≤ P.length) (e : G.Edge) (he : e ∈ P.edgeSet) :
    ∃ v ∈ P.vertexSet \ {P.start,P.finish}, G.IncidentAt e v := by
  obtain ⟨i,rfl⟩ := he
  have hInt : ∃ j : Fin (P.length+1), 0 < j.val ∧ j.val < P.length ∧
      (j = i.castSucc ∨ j = i.succ) := by
    by_cases hi : 0 < i.val
    · exact ⟨i.castSucc,hi,i.isLt,Or.inl rfl⟩
    · exact ⟨i.succ,by change 0 < i.val+1; omega,
        by change i.val+1 < P.length; omega,Or.inr rfl⟩
  obtain ⟨j,hj₁,hj₂,hj⟩ := hInt
  refine ⟨P.vertex j,⟨⟨j,rfl⟩,?_⟩,?_⟩
  · rintro (h|h)
    · have he := congrArg Fin.val (P.vertex_injective h)
      change j.val = 0 at he
      omega
    · have he := congrArg Fin.val (P.vertex_injective h)
      change j.val = P.length at he
      omega
  · rcases hj with rfl|rfl
    · exact (P.incidence i).elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.2)
    · exact (P.incidence i).elim (fun hh => Or.inr hh.2) (fun hh => Or.inl hh.1)

private theorem matched_retained_edge_endpoints {G : FiniteMultigraph} {S : GraphCycle G}
    {k : ℕ} (J : Fin k → GraphPath G)
    (hJ : ∀ i, (J i).edgeSet ⊆ S.edgeSet)
    (hJV : ∀ i, (J i).vertexSet ⊆ S.vertexSet)
    (e : G.Edge) (he : e ∈ riverRetainedEdges S J) :
    G.src e ∈ riverRetainedVertices S J ∧ G.dst e ∈ riverRetainedVertices S J := by
  have hSE : e ∈ S.edgeSet := he.1
  have hEnd : G.src e ∈ S.vertexSet ∧ G.dst e ∈ S.vertexSet := by
    obtain ⟨j,rfl⟩ := hSE
    exact (S.incidence j).elim (fun h => ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩)
      (fun h => ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩)
  have help (v : G.Vertex) (hv : v ∈ S.vertexSet) (hI : G.IncidentAt e v) :
      v ∈ riverRetainedVertices S J := by
    refine ⟨hv,?_⟩
    intro hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    have hh := (J i).consumes_cycle_incidence_at_inner_vertex S (hJV i) (hJ i) hi e hSE hI
    exact he.2 (mem_iUnion.mpr ⟨i,hh⟩)
  exact ⟨help _ hEnd.1 (Or.inl rfl),help _ hEnd.2 (Or.inr rfl)⟩

/-- Exact matched physical bridges between the two independent Menger
buffers. Their geometry still needs ordered linking; this certificate does
not assume the requested final cycle, replacements, or global splice. -/
structure PositiveRiverMatchedBridges {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    (B : PositiveRiverBilateral ha cut) where
  path : Fin cut.count → GraphPath G
  start_eq : ∀ i, (path i).start = (B.outerPath i).finish
  finish_eq : ∀ i, (path i).finish = (B.innerPath i).finish
  pair_disjoint : ∀ i j, i ≠ j → Disjoint (path i).vertexSet (path j).vertexSet
  avoids_retained : ∀ i, Disjoint (path i).vertexSet (riverRetainedVertices S cut.river)
  outer_seam : ∀ i j, A.drawing.pathImage (B.outerPath i) ∩ A.drawing.pathImage (path j) ⊆
    {A.drawing.vertexPoint (path j).start}
  inner_seam : ∀ i j, A.drawing.pathImage (B.innerPath i) ∩ A.drawing.pathImage (path j) ⊆
    {A.drawing.vertexPoint (path j).finish}
  central_trace : ∀ i, A.drawing.pathImage (path i) ∩
      R.toWeakRailedAnnulus.trimOpen (8*tau N+10) (combing_route_fit N a ha) =
    A.drawing.pathImage (R.rail (B.chosen i)) ∩
      R.toWeakRailedAnnulus.trimOpen (8*tau N+10) (combing_route_fit N a ha)

/-- Ordered physical matching is the only nontrivial coupling required
between the two buffer systems: concatenate each actual bridge to its
two named physical roots, preserving the exact open-middle trace. -/
theorem PositiveRiverMatchedBridges.replacements {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    {B : PositiveRiverBilateral ha cut} (M : PositiveRiverMatchedBridges B) :
    Nonempty (PositiveRiverReplacements R S cut.river
      (8*tau N+10) (combing_route_fit N a ha)) := by
  classical
  let Ret := riverRetainedVertices S cut.river
  let O := B.outerPath
  let I := B.innerPath
  let J := M.path
  let d := A.drawing
  have vpoint (p : GraphPath G) {v : G.Vertex} (h : v ∈ p.vertexSet) :
      d.vertexPoint v ∈ d.pathImage p := Or.inl ⟨v,h,rfl⟩
  have startmem (p : GraphPath G) : p.start ∈ p.vertexSet := ⟨0,rfl⟩
  have finishmem (p : GraphPath G) : p.finish ∈ p.vertexSet := ⟨Fin.last p.length,rfl⟩
  have rootRet (i : Fin cut.count) (z : G.Vertex)
      (hz : z = (cut.river i).start ∨ z = (cut.river i).finish) : z ∈ Ret := by
    have hv : z ∈ (cut.river i).vertexSet :=
      hz.elim (fun h => h ▸ startmem _) (fun h => h ▸ finishmem _)
    refine ⟨cut.river_vertices_in_cycle i hv,?_⟩
    intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    by_cases he : j = i
    · subst j
      exact hj.2 hz
    · exact disjoint_left.mp (cut.rivers_meet_only_at_ends j i he) hj hv
  have hRO (i : Fin cut.count) : (O i).start ∈ Ret := by
    rw [B.outer_starts]; exact rootRet i _ (Or.inl rfl)
  have hRI (i : Fin cut.count) : (I i).start ∈ Ret := by
    rw [B.inner_starts]; exact rootRet i _ (Or.inr rfl)
  have hB (i j : Fin cut.count) : Disjoint (O i).vertexSet (I j).vertexSet := by
    apply disjoint_left.mpr
    intro v ho hi
    exact disjoint_left.mp (B.buffers_disjoint i j) (vpoint _ ho) (vpoint _ hi)
  have hsO (i j : Fin cut.count) (v : G.Vertex)
      (ho : v ∈ (O i).vertexSet) (hj : v ∈ (J j).vertexSet) : v = (J j).start :=
    d.vertex_injective (M.outer_seam i j ⟨vpoint _ ho,vpoint _ hj⟩)
  have hsI (i j : Fin cut.count) (v : G.Vertex)
      (hi : v ∈ (I i).vertexSet) (hj : v ∈ (J j).vertexSet) : v = (J j).finish :=
    d.vertex_injective (M.inner_seam i j ⟨vpoint _ hi,vpoint _ hj⟩)
  have hoJ (i j : Fin cut.count) (hne : i ≠ j) :
      Disjoint (O i).vertexSet (J j).vertexSet := by
    apply disjoint_left.mpr
    intro v ho hj
    have hev := hsO i j v ho hj
    have hvj : v ∈ (O j).vertexSet := by rw [hev,M.start_eq]; exact finishmem _
    by_cases he : v = (O i).start
    · exact disjoint_left.mp (M.avoids_retained j) hj (he ▸ hRO i)
    · exact disjoint_left.mp (B.outer_disjoint i j hne) ⟨ho,he⟩ hvj
  have hiJ (i j : Fin cut.count) (hne : i ≠ j) :
      Disjoint (I i).vertexSet (J j).vertexSet := by
    apply disjoint_left.mpr
    intro v hi hj
    have hev := hsI i j v hi hj
    have hvj : v ∈ (I j).vertexSet := by rw [hev,M.finish_eq]; exact finishmem _
    by_cases he : v = (I i).start
    · exact disjoint_left.mp (M.avoids_retained j) hj (he ▸ hRI i)
    · exact disjoint_left.mp (B.inner_disjoint i j hne) ⟨hi,he⟩ hvj
  have hnon (p : GraphPath G) (h : p.start ≠ p.finish) : 0 < p.length := by
    by_contra hn
    have hz : p.length = 0 := by omega
    apply h
    apply congrArg p.vertex
    apply Fin.ext
    change 0 = p.length
    exact hz.symm
  have hlenO (i : Fin cut.count) : 0 < (O i).length := by
    apply hnon
    intro h
    have hi : (J i).start ∈ Ret := by rw [M.start_eq,← h]; exact hRO i
    exact disjoint_left.mp (M.avoids_retained i) (startmem _) hi
  have hlenJ (i : Fin cut.count) : 0 < (J i).length := by
    apply hnon
    intro he
    have hh := (M.start_eq i).symm.trans (he.trans (M.finish_eq i))
    exact disjoint_left.mp (hB i i) (finishmem _) (hh ▸ finishmem _)
  have hbuild (i : Fin cut.count) : ∃ P : GraphPath G,
      2 ≤ P.length ∧ P.start = (cut.river i).start ∧ P.finish = (cut.river i).finish ∧
      P.vertexSet = ((O i).vertexSet ∪ (J i).vertexSet) ∪ (I i).vertexSet ∧
      P.edgeSet = ((O i).edgeSet ∪ (J i).edgeSet) ∪ (I i).edgeSet ∧
      d.pathImage P = (d.pathImage (O i) ∪ d.pathImage (J i)) ∪ d.pathImage (I i) := by
    have h1 : (O i).vertexSet ∩ (J i).vertexSet = {(O i).finish} := by
      apply subset_antisymm
      · rintro v ⟨ho,hj⟩
        exact (hsO i i v ho hj).trans (M.start_eq i)
      · exact singleton_subset_iff.mpr
          ⟨finishmem _, (M.start_eq i) ▸ startmem _⟩
    obtain ⟨P,hp,hs,hf,hv,he⟩ := graphPath_concat_exists (O i) (J i)
      (M.start_eq i).symm h1
    let Q := positiveRiver_reverse (I i)
    obtain ⟨hqs,hqf,hqv,hqe⟩ := positiveRiver_reverse_support (I i)
    have hj : P.finish = Q.start := hf.trans ((M.finish_eq i).trans hqs.symm)
    have h2 : P.vertexSet ∩ Q.vertexSet = {P.finish} := by
      rw [hv,hqv]
      apply subset_antisymm
      · rintro v ⟨ho|hk,hi⟩
        · exact (disjoint_left.mp (hB i i) ho hi).elim
        · exact (hsI i i v hi hk).trans hf.symm
      · exact singleton_subset_iff.mpr
          ⟨Or.inr (hf.symm ▸ finishmem _), (hf.trans (M.finish_eq i)) ▸ finishmem _⟩
    obtain ⟨W,hw,hws,hwf,hwv,hwe⟩ := graphPath_concat_exists P Q hj h2
    have hlen : 2 ≤ W.length := by rw [hw,hp]; have := hlenO i; have := hlenJ i; omega
    have hImg := matched_path_image_union d P Q W hwv hwe
    have hQImg : d.pathImage Q = d.pathImage (I i) := by
      unfold LocalDrawing.pathImage
      rw [hqv,hqe]
    rw [matched_path_image_union d (O i) (J i) P hv he,hQImg] at hImg
    rw [hv,hqv] at hwv
    rw [he,hqe] at hwe
    exact ⟨W,hlen,hws.trans (hs.trans (B.outer_starts i)),
      hwf.trans (hqf.trans (B.inner_starts i)),hwv,hwe,hImg⟩
  choose P hlen hstart hfinish hV hE hImg using hbuild
  have hRet (i : Fin cut.count) :
      Disjoint ((P i).vertexSet \ {(P i).start,(P i).finish}) Ret := by
    apply disjoint_left.mpr
    rintro v ⟨h,hne⟩ hr
    rw [hV] at h
    rcases h with (ho|hj)|hi
    · exact disjoint_left.mp (B.outer_retained i)
        ⟨ho,fun he => hne (Or.inl (he.trans ((B.outer_starts i).trans (hstart i).symm)))⟩ hr
    · exact disjoint_left.mp (M.avoids_retained i) hj hr
    · exact disjoint_left.mp (B.inner_retained i)
        ⟨hi,fun he => hne (Or.inr (he.trans ((B.inner_starts i).trans (hfinish i).symm)))⟩ hr
  have hDis (i j : Fin cut.count) (hne : i ≠ j) :
      Disjoint ((P i).vertexSet \ {(P i).start,(P i).finish}) (P j).vertexSet := by
    apply disjoint_left.mpr
    rintro v ⟨hi,hex⟩ hj
    rw [hV] at hi hj
    rcases hi with (ho|hm)|hi <;> rcases hj with (ho'|hm')|hi'
    · exact disjoint_left.mp (B.outer_disjoint i j hne)
        ⟨ho,fun he => hex (Or.inl (he.trans ((B.outer_starts i).trans (hstart i).symm)))⟩ ho'
    · exact disjoint_left.mp (hoJ i j hne) ho hm'
    · exact disjoint_left.mp (hB i j) ho hi'
    · exact disjoint_left.mp (hoJ j i hne.symm) ho' hm
    · exact disjoint_left.mp (M.pair_disjoint i j hne) hm hm'
    · exact disjoint_left.mp (hiJ j i hne.symm) hi' hm
    · exact disjoint_left.mp (hB j i) ho' hi
    · exact disjoint_left.mp (hiJ i j hne) hi hm'
    · exact disjoint_left.mp (B.inner_disjoint i j hne)
        ⟨hi,fun he => hex (Or.inr (he.trans ((B.inner_starts i).trans (hfinish i).symm)))⟩ hi'
  let Y := R.toWeakRailedAnnulus.trimOpen (8*tau N+10) (combing_route_fit N a ha)
  have hout (i) : Disjoint (d.pathImage (O i)) Y := by
    apply disjoint_left.mpr
    intro x hx hy
    have hs : (R.toWeakRailedAnnulus.trimOuterIndex (8*tau N+10) (combing_route_fit N a ha)).val
        > (⟨4*tau N+5,by omega⟩ : Fin a).val := by
      dsimp [WeakRailedAnnulus.trimOuterIndex]; omega
    exact B.outer_trace i hx (R.nested _ _ hs (combing_openDisk_subset_closedDisk _ hy.1))
  have hin (i) : Disjoint (d.pathImage (I i)) Y := by
    apply disjoint_left.mpr
    intro x hx hy
    have hs : (R.toWeakRailedAnnulus.trimInnerIndex (8*tau N+10) (combing_route_fit N a ha)).val
        < (⟨a-4*tau N-6,by omega⟩ : Fin a).val := by
      dsimp [WeakRailedAnnulus.trimInnerIndex]; omega
    exact hy.2 (combing_openDisk_subset_closedDisk _ (R.nested _ _ hs (B.inner_trace i hx)))
  let Jsel := Finset.univ.map B.chosen
  refine ⟨⟨P,hstart,hfinish,hRet,hDis,?_,?_,Jsel,by simp [Jsel],?_⟩⟩
  · intro i j hne
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨v,hv,hvE⟩ := matched_path_edge_has_internal_endpoint (P i) (hlen i) e he
    have hEnd := matched_path_edge_endpoints (P j) e he'
    exact disjoint_left.mp (hDis i j hne) hv (hvE.elim (fun h => h ▸ hEnd.1) (fun h => h ▸ hEnd.2))
  · intro i
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨v,hv,hvE⟩ := matched_path_edge_has_internal_endpoint (P i) (hlen i) e he
    have hEnd := matched_retained_edge_endpoints cut.river cut.river_edges_in_cycle
      cut.river_vertices_in_cycle e he'
    exact disjoint_left.mp (hRet i) hv (hvE.elim (fun h => h ▸ hEnd.1) (fun h => h ▸ hEnd.2))
  · change (⋃ i, d.pathImage (P i)) ∩ Y = (⋃ j ∈ Jsel, d.pathImage (R.rail j)) ∩ Y
    ext p
    constructor
    · rintro ⟨hp,hy⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      rw [hImg] at hi
      rcases hi with (ho|hj)|hi
      · exact (disjoint_left.mp (hout i) ho hy).elim
      · have hc : p ∈ d.pathImage (R.rail (B.chosen i)) ∩ Y := M.central_trace i ▸ ⟨hj,hy⟩
        exact ⟨mem_iUnion₂.mpr ⟨B.chosen i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,hc.1⟩,hc.2⟩
      · exact (disjoint_left.mp (hin i) hi hy).elim
    · rintro ⟨hp,hy⟩
      obtain ⟨r,hr,hp⟩ := mem_iUnion₂.mp hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
      have hc : p ∈ d.pathImage (J i) ∩ Y := (M.central_trace i).symm ▸ ⟨hp,hy⟩
      refine ⟨mem_iUnion.mpr ⟨i,?_⟩,hy⟩
      rw [hImg]
      exact Or.inl (Or.inr hc.1)

end Q23.Repair
#print axioms Q23.Repair.PositiveRiverMatchedBridges.replacements
