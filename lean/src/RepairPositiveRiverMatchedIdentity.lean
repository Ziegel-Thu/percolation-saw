import RepairPositiveRiverMatchedJoin

open Set
namespace Q23.Repair

/-- If the two strict buffers return already matched outlets, the actual
supplied rail bridges automatically form a valid matched family. Their
entire support lies in the early closed trim, so no retained support is
touched. The arbitrary-permutation case is not assumed here. -/
theorem PositiveRiverBilateralBridges.matched_of_identity {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    {B : PositiveRiverBilateral ha cut} (M : PositiveRiverBilateralBridges B)
    (hperm : ∀ i, B.perm i = i) : Nonempty (PositiveRiverMatchedBridges B) := by
  let c : Fin a := ⟨4*tau N+5,by omega⟩
  let d : Fin a := ⟨a-4*tau N-6,by omega⟩
  have hcd : c.val < d.val := by dsimp [c,d]; omega
  have hce : (⟨(2*tau N+4)+(2*tau N+2)-1,by omega⟩ : Fin a) = c := Fin.ext (by dsimp [c]; omega)
  have hde : (⟨a-(2*tau N+4)-(2*tau N+2),by omega⟩ : Fin a) = d := Fin.ext (by dsimp [d]; omega)
  have hC (i) : (M.path i).start ∈ (R.circle c).cycle.vertexSet := by
    obtain ⟨_,u,_,hU,_,hu,_,_⟩ := B.outer.rail_endpoints (B.chosen i)
    rw [hce] at hu
    exact ((M.start_eq i).trans ((B.outer_finishes i).trans hU)).symm ▸ hu
  have hD (i) : (M.path i).finish ∈ (R.circle d).cycle.vertexSet := by
    obtain ⟨v,_,hV,_,hv,_,_,_⟩ := B.inner.rail_endpoints i
    rw [hde] at hv
    exact ((M.finish_eq i).trans hV).symm ▸ hv
  have region (i) : A.drawing.pathImage (M.path i) ⊆ closedAnnulus (R.circle c).disk (R.circle d).disk := by
    intro x hx
    by_cases hs : x = A.drawing.vertexPoint (M.path i).start
    · rw [hs]
      have hb := ((R.circle c).mem_boundary_iff_vertex _).mpr (hC i)
      rw [(R.circle c).disk.boundary_eq_closed_sdiff_open] at hb
      exact ⟨hb.1, fun hd => hb.2 (R.nested c d hcd (combing_openDisk_subset_closedDisk _ hd))⟩
    · by_cases ht : x = A.drawing.vertexPoint (M.path i).finish
      · rw [ht]
        have hb := ((R.circle d).mem_boundary_iff_vertex _).mpr (hD i)
        rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at hb
        exact ⟨combing_openDisk_subset_closedDisk _ (R.nested c d hcd hb.1),hb.2⟩
      · have hmem : x ∈ A.drawing.pathInterior (M.path i) := ⟨hx,fun h => h.elim hs ht⟩
        have hh := M.trace i hmem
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
  refine ⟨⟨M.path,M.start_eq,?_,?_,?_,M.outer_seam,M.inner_seam,M.central_trace⟩⟩
  · intro i
    rw [M.finish_eq, B.inner_finishes,hperm]
  · intro i j hne
    exact (R.rails_disjoint _ _ (B.chosen.injective.ne hne)).mono
      (M.vertex_support i) (M.vertex_support j)
  · intro i
    apply disjoint_left.mpr
    intro v hv hr
    have hp : A.drawing.vertexPoint v ∈ A.drawing.pathImage (M.path i) := Or.inl ⟨v,hv,rfl⟩
    have hret : A.drawing.vertexPoint v ∈ A.drawing.graphImage (riverRetainedVertices S cut.river)
        (riverRetainedEdges S cut.river) := Or.inl ⟨v,hr,rfl⟩
    exact disjoint_left.mp cut.retained_avoids_trim hret (further (region i hp))

/-- In the single-river case one cannot get the wrong pairing, because the
entire outlet permutation has one element. This produces real straight
physical replacement paths, prior to the separate exact cycle splice. -/
theorem positiveRiver_single_replacements {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (ha : 22*tau N+36 ≤ a)
    (cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha))
    (hs : 4*tau N+4 ≤ s) (h : cut.count = 1) :
    Nonempty (PositiveRiverReplacements R S cut.river
      (8*tau N+10) (combing_route_fit N a ha)) := by
  obtain ⟨B⟩ := positiveRiver_bilateral_routing ha cut hs (by omega)
  obtain ⟨M⟩ := positiveRiver_bilateral_bridges B
  obtain ⟨K⟩ := M.matched_of_identity (fun i => Fin.ext (by
    have := i.isLt
    have := (B.perm i).isLt
    omega))
  exact K.replacements

end Q23.Repair
#print axioms Q23.Repair.PositiveRiverBilateralBridges.matched_of_identity
#print axioms Q23.Repair.positiveRiver_single_replacements
