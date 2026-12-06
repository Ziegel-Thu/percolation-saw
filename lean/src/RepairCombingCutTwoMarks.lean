import RepairCombingCutPhysicalPieces
import RepairDrawnCycleJordan

open Set
namespace Q23.Repair
noncomputable section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus A a s) (hw : 4 ≤ a) (S : GraphCycle G)

local notation "O" => R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
local notation "I" => R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)
local notation "W" => R.toWeakRailedAnnulus.trimOpen 1 hw
local notation "d" => A.drawing
set_option quotPrecheck false
local notation "V" => (O).cycle.vertexSet ∪ (I).cycle.vertexSet
local notation "K" => closedAnnulus (O).disk (I).disk

private theorem workClosed_subset_closedRegion : K ⊆ A.closedRegion := by
  let i := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  let j := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
  let first : Fin a := ⟨0,by omega⟩
  let last : Fin a := ⟨a-1,by omega⟩
  have hfo : first.val < i.val := by dsimp [first,i,WeakRailedAnnulus.trimOuterIndex]; omega
  have hjl : j.val < last.val := by dsimp [last,j,WeakRailedAnnulus.trimInnerIndex]; omega
  have hout : (O).disk.closedDisk ⊆ A.outer.openDisk := by
    have h := R.nested first i hfo
    have hclosed := R.outer_boundary first rfl
    exact h.trans (JordanDisk.openDisk_subset_of_closedDisk_subset hclosed.le)
  have hin : A.inner.closedDisk ⊆ (I).disk.openDisk := by
    rw [← R.inner_boundary last (by dsimp [last]; omega)]
    exact R.nested j last hjl
  exact fun _ hx => ⟨combing_openDisk_subset_closedDisk _ (hout hx.1),fun hs => hx.2
    (hin (combing_openDisk_subset_closedDisk _ hs))⟩

private theorem workOpen_subset_actualOpen : W ⊆ A.openRegion := by
  let i := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  let j := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
  let first : Fin a := ⟨0,by omega⟩
  let last : Fin a := ⟨a-1,by omega⟩
  have hfo : first.val < i.val := by dsimp [first,i,WeakRailedAnnulus.trimOuterIndex]; omega
  have hjl : j.val < last.val := by dsimp [last,j,WeakRailedAnnulus.trimInnerIndex]; omega
  have hout : (O).disk.openDisk ⊆ A.outer.openDisk := by
    have h := R.nested first i hfo
    have hclosed := R.outer_boundary first rfl
    exact (combing_openDisk_subset_closedDisk _).trans
      (h.trans (JordanDisk.openDisk_subset_of_closedDisk_subset hclosed.le))
  have hin : A.inner.closedDisk ⊆ (I).disk.closedDisk := by
    rw [← R.inner_boundary last (by dsimp [last]; omega)]
    exact (R.nested j last hjl).trans (combing_openDisk_subset_closedDisk _)
  exact fun _ h => ⟨hout h.1,fun h' => h.2 (hin h')⟩

private theorem workVertex_open_of_closed_not_mark {v : G.Vertex}
    (hv : (d).vertexPoint v ∈ K) (hn : v ∉ V) : (d).vertexPoint v ∈ W := by
  have ho (h : (d).vertexPoint v ∉ (O).disk.openDisk) : False := by
    apply hn
    apply Or.inl
    apply ((O).mem_boundary_iff_vertex _).mp
    rw [(O).disk.boundary_eq_closed_sdiff_open]
    exact ⟨hv.1,h⟩
  have hi (h : (d).vertexPoint v ∈ (I).disk.closedDisk) : False := by
    apply hn
    apply Or.inr
    apply ((I).mem_boundary_iff_vertex _).mp
    rw [(I).disk.boundary_eq_closed_sdiff_open]
    exact ⟨h,hv.2⟩
  exact ⟨by by_contra h; exact ho h,hi⟩

private theorem mark_not_work_point {v : G.Vertex} (h : v ∈ V) :
    (d).vertexPoint v ∉ W := by
  intro hw'
  rcases h with ho | hi
  · have hh := ((O).mem_boundary_iff_vertex _).mpr ho
    rw [(O).disk.boundary_eq_closed_sdiff_open] at hh
    exact hh.2 hw'.1
  · have hh := ((I).mem_boundary_iff_vertex _).mpr hi
    rw [(I).disk.boundary_eq_closed_sdiff_open] at hh
    exact hw'.2 hh.1

private theorem cycle_endpoints {J : GraphCycle G} {e : G.Edge} (he : e ∈ J.edgeSet) :
    G.src e ∈ J.vertexSet ∧ G.dst e ∈ J.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases J.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩

private theorem workEdge_closed_of_work_hit (e : G.Edge) (hl : e ∈ (d).localEdges)
    {x : Plane} (hx : x ∈ range ((d).edgeArc e hl)) (hW : x ∈ W) :
    range ((d).edgeArc e hl) ⊆ K := by
  have hc : IsClosed K := (O).disk.closedDisk_isClosed.sdiff (I).disk.openDisk_isOpen
  have hnot (J : EmbeddedJordanCycle (d)) (hj : x ∉ J.disk.boundary) : e ∉ J.cycle.edgeSet := by
    intro he
    apply hj
    rw [← J.image_eq_boundary]
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,mem_iUnion.mpr ⟨hl,hx⟩⟩⟩)
  have ho := hnot (O) (fun h => ((O).disk.boundary_eq_closed_sdiff_open ▸ h).2 hW.1)
  have hi := hnot (I) (fun h => hW.2 ((I).disk.boundary_eq_closed_sdiff_open ▸ h).1)
  exact (d).edge_range_subset_of_open_subset_closed e hl hc
    ((annular_work_edge_open_of_hit (O) (I) e hl ho hi hx hW).trans
      (fun _ h => ⟨combing_openDisk_subset_closedDisk _ h.1,
        fun ht => h.2 (combing_openDisk_subset_closedDisk _ ht)⟩))

/-- A path from the work band to an external terminal must encounter a true
work marker. Only edges incident to reached work vertices are assumed drawn. -/
private theorem path_meets_mark_of_start_work_and_end_outside
    (P : GraphPath G) (hs : (d).vertexPoint P.start ∈ W)
    (hf : (d).vertexPoint P.finish ∉ A.closedRegion) :
    ∃ v ∈ P.vertexSet, v ∈ V := by
  by_contra! hn
  have H (i : Fin (P.length+1)) : (d).vertexPoint (P.vertex i) ∈ W := by
    induction i using Fin.induction with
    | zero => exact hs
    | succ i hi =>
      have hinc := P.incidence i
      have hloc := A.interior_complete _ (workOpen_subset_actualOpen R hw hi) _
        (hinc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
      obtain ⟨h₁,h₂⟩ := (d).incident_ends_in_edge_range hloc hinc
      exact workVertex_open_of_closed_not_mark R hw
        (workEdge_closed_of_work_hit R hw _ hloc h₁ hi h₂) (hn _ ⟨_,rfl⟩)
  have hh := H (Fin.last P.length)
  exact hf (workClosed_subset_closedRegion R hw
    ⟨combing_openDisk_subset_closedDisk _ hh.1,fun ht => hh.2 (combing_openDisk_subset_closedDisk _ ht)⟩)

/-- Visiting the work band, at a vertex OR in the middle of an edge, forces
two different genuine work contact indices on a cycle with an outside
terminal. A single shared marked vertex cannot be used twice on a simple
cycle to escape. -/
theorem annular_two_work_markers_of_cycle_visit (t : G.Vertex) (ht : t ∈ S.vertexSet)
    (hTout : (d).vertexPoint t ∉ A.closedRegion)
    (hvisit : ((d).cycleImage S ∩ W).Nonempty) :
    ∃ i ∈ annularWorkMarkers R hw S, ∃ j ∈ annularWorkMarkers R hw S, i ≠ j := by
  have derive (v : G.Vertex) (hv : v ∈ S.vertexSet) (hvW : (d).vertexPoint v ∈ W) :
      ∃ i ∈ annularWorkMarkers R hw S, ∃ j ∈ annularWorkMarkers R hw S, i ≠ j := by
    have htW : (d).vertexPoint t ∉ W := fun h => hTout (workClosed_subset_closedRegion R hw
      ⟨combing_openDisk_subset_closedDisk _ h.1,fun ht' => h.2 (combing_openDisk_subset_closedDisk _ ht')⟩)
    have hne : v ≠ t := fun h => htW (h ▸ hvW)
    have hnv : v ∉ V := fun h => mark_not_work_point R hw h hvW
    have hnt : t ∉ V := by
      intro h
      rcases h with h | h
      · exact hTout (R.circles_in_annulus _ (Or.inl ⟨t,h,rfl⟩))
      · exact hTout (R.circles_in_annulus _ (Or.inl ⟨t,h,rfl⟩))
    obtain ⟨i,rfl⟩ := hv
    obtain ⟨j,rfl⟩ := ht
    have hij : i ≠ j := fun h => hne (congrArg S.vertex h)
    obtain ⟨P,Q,_,_,hPs,hPf,hQs,hQf,_,_,hcover,hdis⟩ := graphCycle_arc_partition S i j hij
    obtain ⟨Q',_,hr₁,hr₂,hrV,_⟩ := graphPath_reverse_exists Q
    obtain ⟨p,hp,hpm⟩ := path_meets_mark_of_start_work_and_end_outside R hw P (hPs.symm ▸ hvW)
      (hPf.symm ▸ hTout)
    obtain ⟨q,hq,hqm⟩ := path_meets_mark_of_start_work_and_end_outside R hw Q'
      (hr₁.symm ▸ hQf.symm ▸ hvW) (hr₂.symm ▸ hQs.symm ▸ hTout)
    rw [hrV] at hq
    have hpq : p ≠ q := by
      intro h
      subst q
      rcases hdis ⟨hp,hq⟩ with h | h
      · exact hnv (h ▸ hpm)
      · exact hnt (h ▸ hpm)
    have hpS : p ∈ S.vertexSet := hcover ▸ Or.inl hp
    have hqS : q ∈ S.vertexSet := hcover ▸ Or.inr hq
    obtain ⟨i,hi⟩ := hpS
    obtain ⟨j,hj⟩ := hqS
    exact ⟨i,(show S.vertex i ∈ V by rwa [hi]),j,(show S.vertex j ∈ V by rwa [hj]),
      fun h => hpq (hi.symm.trans ((congrArg S.vertex h).trans hj))⟩
  obtain ⟨x,hx,hW⟩ := hvisit
  rcases hx with ⟨v,hv,rfl⟩ | hx
  · exact derive v hv hW
  · obtain ⟨e,he⟩ := mem_iUnion.mp hx
    have hp : ∃ (_ : e ∈ S.edgeSet), x ∈ (d).edgeImage e := mem_iUnion.mp he
    obtain ⟨he,h⟩ := hp
    obtain ⟨hl,hx⟩ := mem_iUnion.mp h
    have hc := workEdge_closed_of_work_hit R hw e hl hx hW
    have h₁ := hc ⟨intervalZero,(d).arc_start e hl⟩
    have h₂ := hc ⟨intervalOne,(d).arc_end e hl⟩
    obtain ⟨hs,ht⟩ := cycle_endpoints he
    by_cases hs' : G.src e ∈ V
    · by_cases ht' : G.dst e ∈ V
      · have hne : G.src e ≠ G.dst e := by
          obtain ⟨i,rfl⟩ := he
          intro heq
          have hInv : i ≠ cycleNext S.length (by have := S.length_ge_two; omega) i := by
            intro h
            have hh := congrArg Fin.val h
            change i.val = (i.val+1)%S.length at hh
            have := S.length_ge_two
            have := i.isLt
            by_cases hhsmall : i.val + 1 < S.length
            · rw [Nat.mod_eq_of_lt hhsmall] at hh
              omega
            · have he : i.val+1 = S.length := by omega
              rw [he,Nat.mod_self] at hh
              omega
          apply hInv
          apply S.vertex_injective
          rcases S.incidence i with ⟨a,b⟩ | ⟨a,b⟩
          · exact a.symm.trans (heq.trans b)
          · exact b.symm.trans (heq.symm.trans a)
        obtain ⟨i,hi⟩ := hs
        obtain ⟨j,hj⟩ := ht
        exact ⟨i,(show S.vertex i ∈ V by rwa [hi]),j,(show S.vertex j ∈ V by rwa [hj]),
          fun h => hne (hi.symm.trans ((congrArg S.vertex h).trans hj))⟩
      · exact derive _ ht (workVertex_open_of_closed_not_mark R hw h₂ ht')
    · exact derive _ hs (workVertex_open_of_closed_not_mark R hw h₁ hs')

/-- All finite extraction and untouched complement checks are discharged.
Only the quantitative cap/river estimates for the chosen source remain. -/
theorem annular_bounded_river_cut_of_physical_estimates_complete (N : ℕ)
    (ha : 22 * tau N + 36 ≤ a)
    (T : Set G.Vertex) (hT : T.Nonempty) (hS : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, (d).vertexPoint v ∉ A.closedRegion)
    (hcount : Fintype.card (AnnularTransversePiece R hw S) ≤ 2 * tau N + 2)
    (hcap : ∀ J : AnnularActivePiece R hw S, J.cap R hw S →
      Disjoint ((d).pathInterior (J.val.path S))
        (R.toWeakRailedAnnulus.trimClosed (2 * tau N + 4) (combing_cut_fit N a ha))) :
    ∃ cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha),
      cut.count ≤ 2 * tau N + 2 ∧ T ⊆ riverRetainedVertices S cut.river := by
  by_cases hvisit : ((d).cycleImage S ∩ W).Nonempty
  · obtain ⟨t,ht⟩ := hT
    have hm := annular_two_work_markers_of_cycle_visit R hw S t (hS ht) (hTout t ht) hvisit
    exact annular_bounded_river_cut_of_physical_estimates R hw S N ha T hS hTout hm hcount hcap
  · let b := 2 * tau N + 4
    have hfit := combing_cut_fit N a ha
    have hsub : R.toWeakRailedAnnulus.trimClosed b hfit ⊆ W := by
      let i := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
      let j := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
      let i' := R.toWeakRailedAnnulus.trimOuterIndex b hfit
      let j' := R.toWeakRailedAnnulus.trimInnerIndex b hfit
      have h₁ : i.val < i'.val := by dsimp [i,i',b,WeakRailedAnnulus.trimOuterIndex]; omega
      have h₂ : j'.val < j.val := by dsimp [j,j',b,WeakRailedAnnulus.trimInnerIndex]; omega
      exact fun _ hx => ⟨R.nested i i' h₁ hx.1,fun h => hx.2 (R.nested j' j h₂ h)⟩
    let P : AnnularOriginalRivers R S := {
      work_fit := hw
      count := 0
      river := Fin.elim0
      positive := fun i => Fin.elim0 i
      vertices_in_source := fun i => Fin.elim0 i
      edges_in_source := fun i => Fin.elim0 i
      local_edges := fun i => Fin.elim0 i
      outer_end := fun i => Fin.elim0 i
      inner_end := fun i => Fin.elim0 i
      interior := fun i => Fin.elim0 i
      disjoint := fun i => Fin.elim0 i
      incident_consumed := fun i => Fin.elim0 i }
    have hcover : (d).cycleImage S ∩ R.toWeakRailedAnnulus.trimClosed b hfit ⊆
        ⋃ i, (d).pathInterior (P.river i) := fun x hx => (hvisit ⟨x,hx.1,hsub hx.2⟩).elim
    obtain ⟨C,hC,hretain⟩ := P.assemble hfit T hS hTout hcover
    exact ⟨C, hC.symm ▸ Nat.zero_le _, hretain⟩

#print axioms annular_two_work_markers_of_cycle_visit
#print axioms annular_bounded_river_cut_of_physical_estimates_complete
end
end Q23.Repair
