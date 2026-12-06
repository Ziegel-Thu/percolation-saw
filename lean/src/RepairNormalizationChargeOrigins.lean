import RepairNormalizationData

namespace Q23.Repair.Normalization

/-- Obtain the raw positive origin map from actual route-singleton images and
pairwise physical route disjointness; not a numeric cost assumption. -/
theorem positive_origins_of_images {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} (C : NestedJordanCycles D r)
    (S : GraphCycle G) (S0 : GraphCycle H) (D' : LocalDiskEmbedding H)
    (C' : NestedJordanCycles D' r) (M : ZeroBranchRouteChecks (H := H) C S)
    (himages : ActualCircleImages C S S0 D' C' M) :
    Nonempty (PositiveOrigins C S S0 M) := by
  classical
  let origin : {f : H.Edge // f ∈ S0.edgeSet} → G.Edge := fun f =>
    Classical.choose ((himages.S_edges f.val).mp f.property)
  have origin_spec (f : {f : H.Edge // f ∈ S0.edgeSet}) :
      origin f ∈ S.edgeSet ∧ origin f ∉ circleEdges C ∧
        (M.route f.val).length = 1 ∧ (M.route f.val).edgeSet = {origin f} :=
    Classical.choose_spec ((himages.S_edges f.val).mp f.property)
  have origin_injective : Function.Injective origin := by
    intro f g heq
    apply Subtype.ext
    by_contra hne
    have hf : origin f ∈ (M.route f.val).edgeSet := by
      rw [(origin_spec f).2.2.2]
      simp
    have hg : origin f ∈ (M.route g.val).edgeSet := by
      rw [(origin_spec g).2.2.2]
      simpa using heq
    exact Set.disjoint_left.mp (M.route_edge_disjoint f.val g.val hne) hf hg
  refine ⟨{ origin := ⟨origin, origin_injective⟩
            source_exact := ?_
            route_singleton := ?_
            route_zero := ?_ }⟩
  · ext e
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨(origin_spec f).1, (origin_spec f).2.1⟩
    · rintro ⟨heS, heC⟩
      have hret : e ∈ retainedEdges C S := Or.inl heS
      rcases M.retained_edge_accounting e hret with ⟨x, hx⟩ | ⟨f, hf⟩
      · exact False.elim (heC ((M.branch_zero x hx).2))
      · have hfS : f ∈ S0.edgeSet := by
          rcases himages.no_extra_edges f with hfS | ⟨i, hi⟩
          · exact hfS
          · exfalso
            apply heC
            change e ∈ ⋃ i, (C.circle i).cycle.edgeSet
            exact Set.mem_iUnion.mpr ⟨i, himages.circle_routes_forward i f hi hf⟩
        let f' : {f : H.Edge // f ∈ S0.edgeSet} := ⟨f, hfS⟩
        refine ⟨f', ?_⟩
        have he : e ∈ ({origin f'} : Set G.Edge) := by
          rw [← (origin_spec f').2.2.2]
          exact hf
        exact (Set.mem_singleton_iff.mp he).symm
  · intro f
    exact ⟨(origin_spec f).2.2.1, (origin_spec f).2.2.2⟩
  · intro f hf e he
    rcases himages.no_extra_edges f with hfS | ⟨i, hi⟩
    · exact False.elim (hf hfS)
    · change e ∈ ⋃ i, (C.circle i).cycle.edgeSet
      exact Set.mem_iUnion.mpr ⟨i, himages.circle_routes_forward i f hi he⟩


end Q23.Repair.Normalization
#print axioms Q23.Repair.Normalization.positive_origins_of_images
