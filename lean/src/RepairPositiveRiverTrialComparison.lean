import RepairPositiveRiverPermutedFull
import RepairPositiveRiverPermutedShoulder
import RepairPositiveRiverBilateralGeometry

open Set
namespace Q23.Repair

/-- Turn an arbitrarily prescribed strict shoulder routing into a comparison
linkage of the same literal original roots inside the original work annulus. -/
theorem PositiveRiverProperBy.comparison_paths {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    {B : PositiveRiverBilateral ha cut} {σ : Fin cut.count ≃ Fin cut.count}
    (K : PositiveRiverProperBy B σ)
    (hOL : ∀ i, 0 < (B.outerPath i).length) (hIL : ∀ i, 0 < (B.innerPath i).length) :
    ∃ P : Fin cut.count → GraphPath G,
      (∀ i, 2 ≤ (P i).length ∧ (P i).start = (cut.river i).start ∧
        (P i).finish = (cut.river (σ i)).finish ∧
        ((B.outerPath i).edgeSet ∪ (B.innerPath (σ i)).edgeSet) ⊆ (P i).edgeSet ∧
        (P i).edgeSet ⊆ A.drawing.localEdges ∧
        A.drawing.pathImage (P i) ⊆ R.toWeakRailedAnnulus.trimClosed 1 cut.work_fit) ∧
      (∀ i j, i ≠ j → Disjoint ((P i).vertexSet \ {(P i).start,(P i).finish}) (P j).vertexSet) := by
  let P := K.path
  have hstart := K.start_eq
  have hfinish := K.finish_eq
  have hproper := K.proper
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
    obtain ⟨v,_,hV,_,hv,_,_,_⟩ := B.inner.rail_endpoints (B.perm (σ i))
    rw [hde] at hv
    exact ((hfinish i).trans ((B.inner_finishes (σ i)).trans hV)).symm ▸ hv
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
  have ho (i j) : A.drawing.pathImage (B.outerPath i) ∩ A.drawing.pathImage (P j) ⊆
      {A.drawing.vertexPoint (P j).start} := by
    intro p hp
    change p = A.drawing.vertexPoint (P j).start
    by_contra hps
    by_cases hpf : p = A.drawing.vertexPoint (P j).finish
    · have hb := ((R.circle d).mem_boundary_iff_vertex _).mpr (hD j)
      rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at hb
      exact B.outer_trace i hp.1 (hpf.symm ▸ R.nested c d hcd hb.1)
    · exact B.outer_trace i hp.1 (hproper j ⟨hp.2,fun h => h.elim hps hpf⟩).1
  have hi (i j) : A.drawing.pathImage (B.innerPath i) ∩ A.drawing.pathImage (P j) ⊆
      {A.drawing.vertexPoint (P j).finish} := by
    intro p hp
    change p = A.drawing.vertexPoint (P j).finish
    by_contra hpf
    by_cases hps : p = A.drawing.vertexPoint (P j).start
    · have hb := ((R.circle c).mem_boundary_iff_vertex _).mpr (hC j)
      rw [(R.circle c).disk.boundary_eq_closed_sdiff_open] at hb
      exact hb.2 (R.nested c d hcd (hps ▸ B.inner_trace i hp.1))
    · exact (hproper j ⟨hp.2,fun h => h.elim hps hpf⟩).2 (B.inner_trace i hp.1)
  obtain ⟨W,hW,hD⟩ := positiveRiver_permuted_full_paths B σ P hstart hfinish ho hi K.pair_disjoint hOL hIL
  refine ⟨W,fun i => ⟨(hW i).1,(hW i).2.1,(hW i).2.2.1,?_,?_,?_⟩,hD⟩
  · rw [(hW i).2.2.2.2.1]
    exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
  · rw [(hW i).2.2.2.2.1]
    exact union_subset (union_subset (B.outerLocal i) (K.localEdges i)) (B.innerLocal (σ i))
  · rw [(hW i).2.2.2.2.2]
    exact union_subset (union_subset (B.outerWork i)
      ((region i).trans (further.trans (R.toWeakRailedAnnulus.trimClosed_subset_early_work
        (by omega) (combing_cut_fit N a ha) cut.work_fit)))) (B.innerWork (σ i))

end Q23.Repair
#print axioms Q23.Repair.PositiveRiverProperBy.comparison_paths
