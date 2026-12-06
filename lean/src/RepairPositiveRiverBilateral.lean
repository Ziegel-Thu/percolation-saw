import RepairPositiveRiverInnerRouting

open Set
namespace Q23.Repair

/-- Two strict buffers at the original manuscript indices. The chosen
inner tracks are precisely the outer outputs, not a superset, and the
permutation of the inner paths is kept as independent output. -/
structure PositiveRiverBilateral {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (ha : 22 * tau N + 36 ≤ a)
    (cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)) where
  outer : PositiveRiverOuterStrip cut (2*tau N+2) (by omega) (by omega)
  chosen : Fin cut.count ↪ Fin s
  inner : PositiveRiverInnerStrip cut chosen (2*tau N+2) (by omega) (by omega)
  perm : Fin cut.count ≃ Fin cut.count
  outerPath : Fin cut.count → GraphPath G
  innerPath : Fin cut.count → GraphPath G
  outer_starts : ∀ i, (outerPath i).start = (cut.river i).start
  inner_starts : ∀ i, (innerPath i).start = (cut.river i).finish
  outer_finishes : ∀ i, (outerPath i).finish = (outer.Q (chosen i)).finish
  inner_finishes : ∀ i, (innerPath i).finish = (inner.Q (perm i)).finish
  outer_edges : ∀ i, (outerPath i).edgeSet ⊆ positiveRiver_routeEdges outer.P
    (fun j : Fin (2*tau N+2) => (R.circle ⟨2*tau N+4+j.val,by have := j.isLt; omega⟩).cycle) outer.Q
  inner_edges : ∀ i, (innerPath i).edgeSet ⊆ positiveRiver_routeEdges inner.P
    (fun j : Fin (2*tau N+2) =>
      (R.circle ⟨a-(2*tau N+4)-(2*tau N+2)+j.val,by have := j.isLt; omega⟩).cycle) inner.Q
  outer_retained : ∀ i, Disjoint ((outerPath i).vertexSet \ {(outerPath i).start})
    (riverRetainedVertices S cut.river)
  inner_retained : ∀ i, Disjoint ((innerPath i).vertexSet \ {(innerPath i).start})
    (riverRetainedVertices S cut.river)
  outer_disjoint : ∀ i j, i ≠ j → Disjoint
    ((outerPath i).vertexSet \ {(outerPath i).start}) (outerPath j).vertexSet
  inner_disjoint : ∀ i j, i ≠ j → Disjoint
    ((innerPath i).vertexSet \ {(innerPath i).start}) (innerPath j).vertexSet
  outer_trace : ∀ i, A.drawing.pathImage (outerPath i) ⊆
    (R.circle ⟨4*tau N+5,by omega⟩).disk.openDiskᶜ
  inner_trace : ∀ i, A.drawing.pathImage (innerPath i) ⊆
    (R.circle ⟨a-4*tau N-6,by omega⟩).disk.closedDisk
  buffers_disjoint : ∀ i j, Disjoint (A.drawing.pathImage (outerPath i))
    (A.drawing.pathImage (innerPath j))

/-- Composition at the manuscript's original annular indices. All the
edge and trace statements refer to the original multigraph and drawing. -/
theorem positiveRiver_bilateral_routing {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (ha : 22*tau N+36 ≤ a)
    (cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha))
    (hs : 4*tau N+4 ≤ s) (hr : cut.count ≤ 2*tau N+2) :
    Nonempty (PositiveRiverBilateral ha cut) := by
  let m := 2*tau N+2
  obtain ⟨O,chosen,L,hL,hdL⟩ := positiveRiver_outer_routing cut m
    (by omega) (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega) hr (by omega)
  obtain ⟨I,perm,K,hK,hdK⟩ := positiveRiver_inner_routing cut chosen m
    (by omega) (by dsimp [m]; omega) (by dsimp [m]; omega) hr
  have htraceL (i) : A.drawing.pathImage (L i) ⊆
      (R.circle ⟨4*tau N+5,by omega⟩).disk.openDiskᶜ := by
    have h := (hL i).2.2.2.2
    have he : (⟨(2*tau N+4)+m-1,by dsimp [m]; omega⟩ : Fin a) =
        ⟨4*tau N+5,by omega⟩ := Fin.ext (by dsimp [m]; omega)
    rw [he] at h
    exact h
  have htraceK (i) : A.drawing.pathImage (K i) ⊆
      (R.circle ⟨a-4*tau N-6,by omega⟩).disk.closedDisk := by
    have h := (hK i).2.2.2.2
    have he : (⟨a-(2*tau N+4)-m,by dsimp [m]; omega⟩ : Fin a) =
        ⟨a-4*tau N-6,by omega⟩ := Fin.ext (by dsimp [m]; omega)
    rw [he] at h
    exact h
  refine ⟨⟨O,chosen,I,perm,L,K,
    (fun i => (hL i).1),(fun i => (hK i).1),(fun i => (hL i).2.1),(fun i => (hK i).2.1),
    (fun i => (hL i).2.2.1),(fun i => (hK i).2.2.1),
    (fun i => (hL i).2.2.2.1),(fun i => (hK i).2.2.2.1),
    hdL,hdK,htraceL,htraceK,?_⟩⟩
  intro i j
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  exact htraceL i hx (R.nested ⟨4*tau N+5,by omega⟩
    ⟨a-4*tau N-6,by omega⟩ (by change 4*tau N+5 < a-4*tau N-6; omega) (htraceK j hy))

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_bilateral_routing

namespace Q23.Repair

private theorem bi_boundary {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) {v : G.Vertex} (hv : v ∈ J.cycle.vertexSet) :
    d.vertexPoint v ∈ J.disk.closedDisk ∧ d.vertexPoint v ∉ J.disk.openDisk := by
  have h := (J.mem_boundary_iff_vertex v).mpr hv
  rwa [J.disk.boundary_eq_closed_sdiff_open] at h

/-- The real interval between the last outer contact and the first inner
contact. Its entire path interior, including edge interiors, is strictly
between the two circles. Its supports contain the original edge identities. -/
theorem positiveRiver_rail_bridge_aligned {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (r : Fin s) (c d : Fin a)
    (hcd : c.val < d.val) (u v : Fin ((R.rail r).length+1))
    (hu : (R.rail r).vertex u ∈ (R.circle c).cycle.vertexSet)
    (hv : (R.rail r).vertex v ∈ (R.circle d).cycle.vertexSet)
    (hmax : ∀ k, (R.rail r).vertex k ∈ (R.circle c).cycle.vertexSet → k.val ≤ u.val)
    (hmin : ∀ k, (R.rail r).vertex k ∈ (R.circle d).cycle.vertexSet → v.val ≤ k.val) :
    ∃ Q : GraphPath G, Q.start = (R.rail r).vertex u ∧ Q.finish = (R.rail r).vertex v ∧
      Q.vertexSet = {x | ∃ i : Fin ((R.rail r).length+1), u.val ≤ i.val ∧ i.val ≤ v.val ∧ (R.rail r).vertex i = x} ∧
      Q.edgeSet = {e | ∃ i : Fin (R.rail r).length, u.val ≤ i.val ∧ i.val < v.val ∧ (R.rail r).edge i = e} ∧
      A.drawing.pathInterior Q ⊆ openAnnulus (R.circle c).disk (R.circle d).disk ∧ Q.length = v.val-u.val ∧
      (∀ k : Fin (Q.length+1), ∃ t : Fin ((R.rail r).length+1),
        t.val = u.val + k.val ∧ Q.vertex k = (R.rail r).vertex t) := by
  let P := R.rail r
  have huv := R.toWeakRailedAnnulus.contact_indices_lt c d hcd r u v hu hv
  obtain ⟨Q,hQL,hQs,hQt,hQV,hQE,hPos⟩ := P.interval_aligned u v huv.le
  have hl (i : Fin P.length) : P.edge i ∈ A.drawing.localEdges := R.rail_edges_local r ⟨i,rfl⟩
  let o : Fin a := ⟨0,by have := R.circles_at_least_two; omega⟩
  let z : Fin a := ⟨a-1,by have := R.circles_at_least_two; omega⟩
  have hStart : A.drawing.vertexPoint P.start ∉ (R.circle d).disk.closedDisk := by
    have ht : A.drawing.vertexPoint P.start ∈ A.drawing.cycleImage (R.circle o).cycle ∩
        A.drawing.pathImage (R.rail r) := by
      rw [R.outer_contact_endpoint o r rfl]
      rfl
    have hAbs := ht.1
    rw [(R.circle o).image_eq_boundary,(R.circle o).disk.boundary_eq_closed_sdiff_open] at hAbs
    exact fun h => hAbs.2 (R.nested o d (by dsimp [o]; omega) h)
  have hFinish : A.drawing.vertexPoint P.finish ∈ (R.circle c).disk.openDisk := by
    have heqZ := R.inner_boundary z (by dsimp [z]; have := R.circles_at_least_two; omega)
    have hh := R.finish_on_inner r
    rw [A.inner.boundary_eq_closed_sdiff_open] at hh
    exact R.nested c z (by dsimp [z]; have := d.isLt; omega) (heqZ.symm ▸ hh.1)
  have hInside (i : Fin (P.length+1)) (hi : u.val < i.val) :
      A.drawing.vertexPoint (P.vertex i) ∈ (R.circle c).disk.openDisk := by
    exact ((R.circle c).circle_inside_iff_path_interval P i (Fin.last P.length)
      (fun k hk _ hh => Nat.not_le_of_lt (hi.trans_le hk) (hmax k hh))
      (fun k _ _ => hl k) (Fin.last P.length) (Nat.le_of_lt_succ i.isLt) le_rfl).mpr hFinish
  have hOutside (i : Fin (P.length+1)) (hi : i.val < v.val) :
      A.drawing.vertexPoint (P.vertex i) ∉ (R.circle d).disk.closedDisk := by
    rcases (R.circle d).path_interval_one_side P 0 i
      (fun k _ hk hh => Nat.not_le_of_lt (lt_of_le_of_lt hk hi) (hmin k hh))
      (fun k _ _ => hl k) with h | h
    · exact (hStart (combing_openDisk_subset_closedDisk _ (h.1 0 le_rfl (Nat.zero_le _)))).elim
    · exact h.1 i (Nat.zero_le _) le_rfl
  have hvtx (i : Fin (P.length+1)) (hi : u.val ≤ i.val) (hj : i.val ≤ v.val)
      (hno : A.drawing.vertexPoint (P.vertex i) ∉
        ({A.drawing.vertexPoint Q.start, A.drawing.vertexPoint Q.finish} : Set Plane)) :
      A.drawing.vertexPoint (P.vertex i) ∈ openAnnulus (R.circle c).disk (R.circle d).disk := by
    have hil : u.val < i.val := by
      rcases lt_or_eq_of_le hi with h | h
      · exact h
      · have he : i = u := (Fin.ext h).symm
        subst i
        exact (hno (Or.inl (congrArg A.drawing.vertexPoint hQs.symm))).elim
    have hir : i.val < v.val := by
      rcases lt_or_eq_of_le hj with h | h
      · exact h
      · have he : i = v := Fin.ext h
        subst i
        exact (hno (Or.inr (congrArg A.drawing.vertexPoint hQt.symm))).elim
    exact ⟨hInside i hil,hOutside i hir⟩
  refine ⟨Q,hQs,hQt,hQV,hQE,?_,hQL,hPos⟩
  rintro x ⟨(⟨w,hw,rfl⟩ | hx),hn⟩
  · rw [hQV] at hw
    obtain ⟨i,hi,hj,rfl⟩ := hw
    exact hvtx i hi hj hn
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hx
    obtain ⟨heQ,hx⟩ := Set.mem_iUnion.mp he
    rw [hQE] at heQ
    obtain ⟨i,hi,hj,rfl⟩ := heQ
    obtain ⟨he,t,rfl⟩ := Set.mem_iUnion.mp hx
    by_cases ht0 : t = intervalZero
    · subst t
      rw [A.drawing.arc_start] at hn ⊢
      rcases P.incidence i with ⟨hs,_⟩ | ⟨hs,_⟩
      · rw [hs] at hn ⊢
        exact hvtx i.castSucc hi hj.le hn
      · rw [hs] at hn ⊢
        exact hvtx i.succ (by change u.val ≤ i.val+1; omega) (by change i.val+1 ≤ v.val; omega) hn
    · by_cases ht1 : t = intervalOne
      · subst t
        rw [A.drawing.arc_end] at hn ⊢
        rcases P.incidence i with ⟨_,hs⟩ | ⟨_,hs⟩
        · rw [hs] at hn ⊢
          exact hvtx i.succ (by change u.val ≤ i.val+1; omega) (by change i.val+1 ≤ v.val; omega) hn
        · rw [hs] at hn ⊢
          exact hvtx i.castSucc hi hj.le hn
      · have hh₁ := hInside i.succ (by change u.val < i.val+1; omega)
        have hh₂ := hOutside i.castSucc hj
        have hinc := P.incidence i
        have hrev : G.Incident (P.edge i) (P.vertex i.succ) (P.vertex i.castSucc) :=
          hinc.elim Or.inr Or.inl
        obtain ⟨he',hin⟩ := (R.circle c).innerEdge_of_incident_inner (hl i) hrev hh₁
        have hout := positiveRiver_edge_closedExterior (R.circle d) (hl i) hinc hh₂
          (Set.mem_iUnion.mpr ⟨hl i,t,rfl⟩)
        have hnon : P.edge i ∉ (R.circle d).cycle.edgeSet := by
          intro heC
          have hmem : A.drawing.vertexPoint (P.vertex i.castSucc) ∈
              A.drawing.cycleImage (R.circle d).cycle :=
            Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨heC,
              Set.mem_iUnion.mpr ⟨hl i,(A.drawing.incident_ends_in_edge_range (hl i) hinc).1⟩⟩⟩)
          rw [(R.circle d).image_eq_boundary,(R.circle d).disk.boundary_eq_closed_sdiff_open] at hmem
          exact hh₂ hmem.1
        refine ⟨hin ⟨t,⟨ht0,ht1⟩,rfl⟩,?_⟩
        intro hc
        have hb : A.drawing.edgeArc (P.edge i) (hl i) t ∈ (R.circle d).disk.boundary := by
          rw [(R.circle d).disk.boundary_eq_closed_sdiff_open]
          exact ⟨hc,hout⟩
        exact Set.disjoint_left.mp ((R.circle d).edge_open_avoids_boundary _ (hl i) hnon)
          ⟨t,⟨ht0,ht1⟩,rfl⟩ hb

theorem positiveRiver_rail_bridge {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (r : Fin s) (c d : Fin a)
    (hcd : c.val < d.val) (u v : Fin ((R.rail r).length+1))
    (hu : (R.rail r).vertex u ∈ (R.circle c).cycle.vertexSet)
    (hv : (R.rail r).vertex v ∈ (R.circle d).cycle.vertexSet)
    (hmax : ∀ k, (R.rail r).vertex k ∈ (R.circle c).cycle.vertexSet → k.val ≤ u.val)
    (hmin : ∀ k, (R.rail r).vertex k ∈ (R.circle d).cycle.vertexSet → v.val ≤ k.val) :
    ∃ Q : GraphPath G, Q.start = (R.rail r).vertex u ∧ Q.finish = (R.rail r).vertex v ∧
      Q.vertexSet = {x | ∃ i : Fin ((R.rail r).length+1), u.val ≤ i.val ∧ i.val ≤ v.val ∧ (R.rail r).vertex i = x} ∧
      Q.edgeSet = {e | ∃ i : Fin (R.rail r).length, u.val ≤ i.val ∧ i.val < v.val ∧ (R.rail r).edge i = e} ∧
      A.drawing.pathInterior Q ⊆ openAnnulus (R.circle c).disk (R.circle d).disk := by
  obtain ⟨Q,hS,hF,hV,hE,hI,_,_⟩ := positiveRiver_rail_bridge_aligned R r c d hcd u v hu hv hmax hmin
  exact ⟨Q,hS,hF,hV,hE,hI⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_rail_bridge

namespace Q23.Repair

/-- A full original rail interval between the routing targets contains
every rail point in any strictly more interior clipped band. -/
theorem positiveRiver_bridge_middle_trace {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (r : Fin s) (c d c₀ d₀ : Fin a)
    (hc : c.val < c₀.val) (hd : d₀.val < d.val)
    (u v : Fin ((R.rail r).length+1))
    (hu : (R.rail r).vertex u ∈ (R.circle c).cycle.vertexSet)
    (hv : (R.rail r).vertex v ∈ (R.circle d).cycle.vertexSet)
    (Q : GraphPath G)
    (hQV : Q.vertexSet =
      {x | ∃ i : Fin ((R.rail r).length+1), u.val ≤ i.val ∧ i.val ≤ v.val ∧ (R.rail r).vertex i = x})
    (hQE : Q.edgeSet =
      {e | ∃ i : Fin (R.rail r).length, u.val ≤ i.val ∧ i.val < v.val ∧ (R.rail r).edge i = e}) :
    A.drawing.pathImage Q ∩ openAnnulus (R.circle c₀).disk (R.circle d₀).disk =
      A.drawing.pathImage (R.rail r) ∩ openAnnulus (R.circle c₀).disk (R.circle d₀).disk := by
  let P := R.rail r
  have hout := R.toWeakRailedAnnulus.prefix_before_circle c c₀ hc r u hu
  have hin := R.toWeakRailedAnnulus.suffix_after_circle d₀ d hd r v hv
  ext x
  constructor
  · rintro ⟨(⟨w,hw,rfl⟩ | hx),hh⟩
    · rw [hQV] at hw
      obtain ⟨i,_,_,rfl⟩ := hw
      exact ⟨Or.inl ⟨_,⟨i,rfl⟩,rfl⟩,hh⟩
    · obtain ⟨e,h⟩ := Set.mem_iUnion.mp hx
      obtain ⟨he,hx⟩ := Set.mem_iUnion.mp h
      rw [hQE] at he
      obtain ⟨i,_,_,rfl⟩ := he
      exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨⟨i,rfl⟩,hx⟩⟩),hh⟩
  · rintro ⟨(⟨w,⟨i,rfl⟩,rfl⟩ | hx),hh⟩
    · have h₁ : u.val ≤ i.val := by
        by_contra! he
        exact hout.1 i he.le (combing_openDisk_subset_closedDisk _ hh.1)
      have h₂ : i.val ≤ v.val := by
        by_contra! he
        exact hh.2 (combing_openDisk_subset_closedDisk _ (hin.1 i he.le))
      exact ⟨Or.inl ⟨_,hQV.symm ▸ ⟨i,h₁,h₂,rfl⟩,rfl⟩,hh⟩
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hx
      obtain ⟨⟨i,rfl⟩,hx⟩ := Set.mem_iUnion.mp he
      obtain ⟨hl,t,rfl⟩ := Set.mem_iUnion.mp hx
      have h₁ : u.val ≤ i.val := by
        by_contra! he
        exact hout.2 i hl he ⟨t,rfl⟩ (combing_openDisk_subset_closedDisk _ hh.1)
      have h₂ : i.val < v.val := by
        by_contra! he
        exact hh.2 (combing_openDisk_subset_closedDisk _ (hin.2 i hl he ⟨t,rfl⟩))
      exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
        ⟨hQE.symm ▸ ⟨i,h₁,h₂,rfl⟩,Set.mem_iUnion.mpr ⟨hl,t,rfl⟩⟩⟩),hh⟩

/-- Bridge data is indexed by the physical rail chosen for each outer
route, not by an asserted common root pairing. Its inner seam agrees with
the inner route at the independent permutation index. -/
structure PositiveRiverBilateralBridges {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    (B : PositiveRiverBilateral ha cut) where
  path : Fin cut.count → GraphPath G
  start_eq : ∀ i, (path i).start = (B.outerPath i).finish
  finish_eq : ∀ i, (path i).finish = (B.inner.Q i).finish
  vertex_support : ∀ i, (path i).vertexSet ⊆ (R.rail (B.chosen i)).vertexSet
  edge_support : ∀ i, (path i).edgeSet ⊆ (R.rail (B.chosen i)).edgeSet
  trace : ∀ i, A.drawing.pathInterior (path i) ⊆ openAnnulus
    (R.circle ⟨4*tau N+5,by omega⟩).disk (R.circle ⟨a-4*tau N-6,by omega⟩).disk
  central_trace : ∀ i, A.drawing.pathImage (path i) ∩
      R.toWeakRailedAnnulus.trimOpen (8*tau N+10) (combing_route_fit N a ha) =
    A.drawing.pathImage (R.rail (B.chosen i)) ∩
      R.toWeakRailedAnnulus.trimOpen (8*tau N+10) (combing_route_fit N a ha)
  outer_seam : ∀ i j, A.drawing.pathImage (B.outerPath i) ∩ A.drawing.pathImage (path j) ⊆
    {A.drawing.vertexPoint (path j).start}
  inner_seam : ∀ i j, A.drawing.pathImage (B.innerPath i) ∩ A.drawing.pathImage (path j) ⊆
    {A.drawing.vertexPoint (path j).finish}

theorem positiveRiver_bilateral_bridges {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    (B : PositiveRiverBilateral ha cut) :
    Nonempty (PositiveRiverBilateralBridges B) := by
  let c : Fin a := ⟨4*tau N+5,by omega⟩
  let d : Fin a := ⟨a-4*tau N-6,by omega⟩
  have hcd : c.val < d.val := by dsimp [c,d]; omega
  have hce : (⟨(2*tau N+4)+(2*tau N+2)-1,by omega⟩ : Fin a) = c := Fin.ext (by dsimp [c]; omega)
  have hde : (⟨a-(2*tau N+4)-(2*tau N+2),by omega⟩ : Fin a) = d := Fin.ext (by dsimp [d]; omega)
  have hB (i : Fin cut.count) :
      ∃ Q : GraphPath G, Q.start = (B.outerPath i).finish ∧ Q.finish = (B.inner.Q i).finish ∧
        Q.vertexSet ⊆ (R.rail (B.chosen i)).vertexSet ∧ Q.edgeSet ⊆ (R.rail (B.chosen i)).edgeSet ∧
        (A.drawing.pathInterior Q ⊆ openAnnulus (R.circle c).disk (R.circle d).disk) ∧
        A.drawing.pathImage Q ∩ R.toWeakRailedAnnulus.trimOpen
          (8*tau N+10) (combing_route_fit N a ha) =
        A.drawing.pathImage (R.rail (B.chosen i)) ∩ R.toWeakRailedAnnulus.trimOpen
          (8*tau N+10) (combing_route_fit N a ha) := by
    obtain ⟨_,u,_,hU,_,hu,_,hmax⟩ := B.outer.rail_endpoints (B.chosen i)
    obtain ⟨v,_,hV,_,hv,_,hmin,_⟩ := B.inner.rail_endpoints i
    rw [hce] at hu hmax
    rw [hde] at hv hmin
    obtain ⟨Q,hQs,hQt,hQV,hQE,himg⟩ := positiveRiver_rail_bridge R (B.chosen i) c d hcd
      u v hu hv hmax hmin
    refine ⟨Q,hQs.trans ((B.outer_finishes i).trans hU).symm,hQt.trans hV.symm,?_,?_,himg,?_⟩
    · rw [hQV]
      rintro _ ⟨k,_,_,rfl⟩
      exact ⟨k,rfl⟩
    · rw [hQE]
      rintro _ ⟨k,_,_,rfl⟩
      exact ⟨k,rfl⟩
    · let W := R.toWeakRailedAnnulus
      let m := 8*tau N+10
      let hm := combing_route_fit N a ha
      exact positiveRiver_bridge_middle_trace R (B.chosen i) c d
        (W.trimOuterIndex m hm) (W.trimInnerIndex m hm)
        (by dsimp [c,W,m,WeakRailedAnnulus.trimOuterIndex]; omega)
        (by dsimp [d,W,m,WeakRailedAnnulus.trimInnerIndex]; omega)
        u v hu hv Q hQV hQE
  choose P hPs hPt hPv hPe hImg hMid using hB
  have hC (i) : (P i).start ∈ (R.circle c).cycle.vertexSet := by
    obtain ⟨_,u,_,hU,_,hu,_,_⟩ := B.outer.rail_endpoints (B.chosen i)
    rw [hce] at hu
    exact ((hPs i).trans ((B.outer_finishes i).trans hU)).symm ▸ hu
  have hD (i) : (P i).finish ∈ (R.circle d).cycle.vertexSet := by
    obtain ⟨v,_,hV,_,hv,_,_,_⟩ := B.inner.rail_endpoints i
    rw [hde] at hv
    exact ((hPt i).trans hV).symm ▸ hv
  refine ⟨⟨P,hPs,hPt,hPv,hPe,hImg,hMid,?_,?_⟩⟩
  · intro i j x hx
    by_contra hnx
    have hnf : x ≠ A.drawing.vertexPoint (P j).finish := fun he =>
      B.outer_trace i hx.1 (he.symm ▸ R.nested c d hcd (bi_boundary (R.circle d) (hD j)).1)
    exact B.outer_trace i hx.1 (hImg j ⟨hx.2,fun h => h.elim hnx hnf⟩).1
  · intro i j x hx
    by_contra hnx
    have hns : x ≠ A.drawing.vertexPoint (P j).start := fun he =>
      (bi_boundary (R.circle c) (hC j)).2 (R.nested c d hcd (he ▸ B.inner_trace i hx.1))
    exact (hImg j ⟨hx.2,fun h => h.elim hns hnx⟩).2 (B.inner_trace i hx.1)

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_bilateral_bridges

#print axioms Q23.Repair.positiveRiver_bridge_middle_trace
