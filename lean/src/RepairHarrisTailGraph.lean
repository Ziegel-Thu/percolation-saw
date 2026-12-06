import RepairHarrisTailData

namespace Q23.RepairPercolation.Harris.Tail

/-- Finite path induction through the old components rooted at changed-edge
endpoints or the original root. No probability or finiteness premise is used. -/
theorem openCluster_subset_oldClusterCover : CoverInclusionLaw := by
  classical
  intro I ω η v hagree w hw
  change Relation.ReflTransGen (openAdj ω) v w at hw
  induction hw with
  | refl =>
    refine Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · simp [seedVertices]
    · exact Relation.ReflTransGen.refl
  | @tail y z hpath hstep ih =>
    obtain ⟨u, hu, hreach⟩ := Set.mem_iUnion.mp ih |>.imp fun _ h => Set.mem_iUnion.mp h
    obtain ⟨hadj, hopen⟩ := hstep
    let e := edgeOfAdjacent y z hadj
    by_cases he : e ∈ I
    · have hz : z ∈ seedVertices I v := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        refine ⟨e, he, ?_⟩
        apply Sym2.mem_toFinset.mpr
        change z ∈ s(y, z)
        exact Sym2.mem_mk_right _ _
      exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, Relation.ReflTransGen.refl⟩⟩
    · have hη : openAdj η y z := by
        refine ⟨hadj, ?_⟩
        have hh := hagree e he
        change ω e = true at hopen
        rw [← hh]
        exact hopen
      exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, hreach.tail hη⟩⟩

/-- Only a finite union of finite sets; no component-counting or ray theorem. -/
theorem oldClusterCover_finite : CoverFiniteLaw := by
  intro η I v hfinite
  exact (seedVertices I v).finite_toSet.biUnion hfinite

theorem infinite_seed_of_finite_change_of_cover
    (hcover : CoverInclusionLaw) (hfinite : CoverFiniteLaw) : InfiniteSeedLaw := by
  classical
  intro I ω η v hagree hInf
  by_contra hnone
  push_neg at hnone
  have hf : (oldClusterCover η I v).Finite := hfinite η I v (fun u hu =>
    Set.not_infinite.mp (hnone u hu))
  exact hInf.not_finite (hf.subset (hcover I ω η v hagree))

theorem any_infinite_finite_change_invariant_of_seed (hseed : InfiniteSeedLaw) :
    FiniteChangeInvariant AnyInfinite := by
  intro I ω η hagree
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u, _, hu⟩ := hseed I ω η v hagree hv
    exact ⟨u, hu⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, _, hu⟩ := hseed I η ω v (fun e he => (hagree e he).symm) hv
    exact ⟨u, hu⟩

theorem any_infinite_finite_change_invariant : FiniteChangeInvariant AnyInfinite :=
  any_infinite_finite_change_invariant_of_seed
    (infinite_seed_of_finite_change_of_cover openCluster_subset_oldClusterCover oldClusterCover_finite)

/-- Deletion preserves SOME infinite component, not necessarily at the old root. -/
theorem some_infinite_after_finite_deletion (I : Finset Edge) (ω : Environment)
    (v : Vertex) (hInf : inInfiniteCluster ω v) :
    ∃ u : Vertex, inInfiniteCluster (eraseFinite I ω) u := by
  have h := (any_infinite_finite_change_invariant I ω (eraseFinite I ω)
    (fun e he => by simp [eraseFinite, he])).1 ⟨v, hInf⟩
  exact h

end Q23.RepairPercolation.Harris.Tail
#print axioms Q23.RepairPercolation.Harris.Tail.openCluster_subset_oldClusterCover
#print axioms Q23.RepairPercolation.Harris.Tail.oldClusterCover_finite
#print axioms Q23.RepairPercolation.Harris.Tail.infinite_seed_of_finite_change_of_cover
#print axioms Q23.RepairPercolation.Harris.Tail.any_infinite_finite_change_invariant
