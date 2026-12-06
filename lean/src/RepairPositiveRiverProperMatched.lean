import RepairPositiveRiverMatchedJoin

open Set
namespace Q23.Repair

/-- Actual proper, disjoint bridges with the required open-middle traces
automatically meet the two Menger buffers only at the correct seams, and
avoid the entire retained graph. -/
theorem PositiveRiverBilateral.matched_of_proper {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    (B : PositiveRiverBilateral ha cut) (P : Fin cut.count → GraphPath G)
    (hstart : ∀ i, (P i).start = (B.outerPath i).finish)
    (hfinish : ∀ i, (P i).finish = (B.innerPath i).finish)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet)
    (hproper : ∀ i, A.drawing.pathInterior (P i) ⊆ openAnnulus
      (R.circle ⟨4*tau N+5,by omega⟩).disk
      (R.circle ⟨a-4*tau N-6,by omega⟩).disk)
    (hcentral : ∀ i, A.drawing.pathImage (P i) ∩
        R.toWeakRailedAnnulus.trimOpen (8*tau N+10) (combing_route_fit N a ha) =
      A.drawing.pathImage (R.rail (B.chosen i)) ∩
        R.toWeakRailedAnnulus.trimOpen (8*tau N+10) (combing_route_fit N a ha)) :
    Nonempty (PositiveRiverMatchedBridges B) := by
  let c : Fin a := ⟨4*tau N+5,by omega⟩
  let d : Fin a := ⟨a-4*tau N-6,by omega⟩
  have hcd : c.val < d.val := by dsimp [c,d]; omega
  have hce : (⟨(2*tau N+4)+(2*tau N+2)-1,by omega⟩ : Fin a) = c := Fin.ext (by dsimp [c]; omega)
  have hde : (⟨a-(2*tau N+4)-(2*tau N+2),by omega⟩ : Fin a) = d := Fin.ext (by dsimp [d]; omega)
  have hC (i) : (P i).start ∈ (R.circle c).cycle.vertexSet := by
    obtain ⟨_,u,_,hU,_,hu,_,_⟩ := B.outer.rail_endpoints (B.chosen i)
    rw [hce] at hu
    exact ((hstart i).trans ((B.outer_finishes i).trans hU)).symm ▸ hu
  have hD (i) : (P i).finish ∈ (R.circle d).cycle.vertexSet := by
    obtain ⟨v,_,hV,_,hv,_,_,_⟩ := B.inner.rail_endpoints (B.perm i)
    rw [hde] at hv
    exact ((hfinish i).trans ((B.inner_finishes i).trans hV)).symm ▸ hv
  have region (i) : A.drawing.pathImage (P i) ⊆ closedAnnulus (R.circle c).disk (R.circle d).disk := by
    intro x hx
    by_cases hs : x = A.drawing.vertexPoint (P i).start
    · rw [hs]
      have hb := ((R.circle c).mem_boundary_iff_vertex _).mpr (hC i)
      rw [(R.circle c).disk.boundary_eq_closed_sdiff_open] at hb
      exact ⟨hb.1, fun hd => hb.2 (R.nested c d hcd (combing_openDisk_subset_closedDisk _ hd))⟩
    · by_cases ht : x = A.drawing.vertexPoint (P i).finish
      · rw [ht]
        have hb := ((R.circle d).mem_boundary_iff_vertex _).mpr (hD i)
        rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at hb
        exact ⟨combing_openDisk_subset_closedDisk _ (R.nested c d hcd hb.1),hb.2⟩
      · have hmem : x ∈ A.drawing.pathInterior (P i) := ⟨hx,fun h => h.elim hs ht⟩
        have hh := hproper i hmem
        exact ⟨combing_openDisk_subset_closedDisk _ hh.1,
          fun hi => hh.2 (combing_openDisk_subset_closedDisk _ hi)⟩
  have further : closedAnnulus (R.circle c).disk (R.circle d).disk ⊆
      R.toWeakRailedAnnulus.trimClosed (2*tau N+4) (combing_cut_fit N a ha) := by
    let u := R.toWeakRailedAnnulus.trimOuterIndex (2*tau N+4) (combing_cut_fit N a ha)
    let v := R.toWeakRailedAnnulus.trimInnerIndex (2*tau N+4) (combing_cut_fit N a ha)
    have hu : u.val < c.val := by dsimp [u,c,WeakRailedAnnulus.trimOuterIndex]; omega
    have hv : d.val < v.val := by dsimp [v,d,WeakRailedAnnulus.trimInnerIndex]; omega
    intro x hx
    exact ⟨combing_openDisk_subset_closedDisk _ (R.nested u c hu hx.1),
      fun hh => hx.2 (R.nested d v hv (combing_openDisk_subset_closedDisk _ hh))⟩
  refine ⟨⟨P,hstart,hfinish,hdisjoint,?_,?_,?_,hcentral⟩⟩
  · intro i
    apply disjoint_left.mpr
    intro v hv hr
    have hp : A.drawing.vertexPoint v ∈ A.drawing.pathImage (P i) := Or.inl ⟨v,hv,rfl⟩
    have hret : A.drawing.vertexPoint v ∈ A.drawing.graphImage (riverRetainedVertices S cut.river)
        (riverRetainedEdges S cut.river) := Or.inl ⟨v,hr,rfl⟩
    exact disjoint_left.mp cut.retained_avoids_trim hret (further (region i hp))
  · intro i j p hp
    change p = A.drawing.vertexPoint (P j).start
    by_contra hps
    by_cases hpf : p = A.drawing.vertexPoint (P j).finish
    · have hb := ((R.circle d).mem_boundary_iff_vertex _).mpr (hD j)
      rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at hb
      exact B.outer_trace i hp.1 (hpf.symm ▸ R.nested c d hcd hb.1)
    · exact B.outer_trace i hp.1 (hproper j ⟨hp.2,fun h => h.elim hps hpf⟩).1
  · intro i j p hp
    change p = A.drawing.vertexPoint (P j).finish
    by_contra hpf
    by_cases hps : p = A.drawing.vertexPoint (P j).start
    · have hb := ((R.circle c).mem_boundary_iff_vertex _).mpr (hC j)
      rw [(R.circle c).disk.boundary_eq_closed_sdiff_open] at hb
      exact hb.2 (R.nested c d hcd (hps ▸ B.inner_trace i hp.1))
    · exact (hproper j ⟨hp.2,fun h => h.elim hps hpf⟩).2 (B.inner_trace i hp.1)

end Q23.Repair
#print axioms Q23.Repair.PositiveRiverBilateral.matched_of_proper
