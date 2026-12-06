import RepairNormalizationData

namespace Q23.Repair.Normalization

/-- Produce the physical off-circle containment that the already-proved
lift-cost/counting module CONSUMES. This is earlier than, and distinct from,
that cost lemma: only actual route/branch edge accounting is supplied here. -/
theorem positive_support_of_route_branch_accounting {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} (C : NestedJordanCycles D r)
    (S : GraphCycle G) (S0 Q : GraphCycle H) (L : GraphCycle G)
    (M : ZeroBranchRouteChecks (H := H) C S) (P : PositiveOrigins C S S0 M)
    (haccount : ∀ e ∈ L.edgeSet,
      (∃ f ∈ Q.edgeSet, e ∈ (M.route f).edgeSet) ∨
      (∃ x ∈ Q.vertexSet, e ∈ (M.branchPath x).edgeSet)) :
    {e | e ∈ L.edgeSet ∧ e ∉ circleEdges C} ⊆
      P.origin '' {f : {f : H.Edge // f ∈ S0.edgeSet} | f.val ∈ Q.edgeSet} := by
  classical
  rintro e ⟨heL, heCircle⟩
  rcases haccount e heL with ⟨f, hfQ, heRoute⟩ | ⟨x, _hxQ, heBranch⟩
  · by_cases hfS0 : f ∈ S0.edgeSet
    · have heSingleton : e ∈ ({P.origin ⟨f, hfS0⟩} : Set G.Edge) := by
        rw [← (P.route_singleton ⟨f, hfS0⟩).2]
        exact heRoute
      exact ⟨⟨f, hfS0⟩, hfQ, (Set.mem_singleton_iff.mp heSingleton).symm⟩
    · exact (heCircle (P.route_zero f hfS0 heRoute)).elim
  · exact (heCircle (M.branch_zero x heBranch).2).elim

end Q23.Repair.Normalization

#print axioms Q23.Repair.Normalization.positive_support_of_route_branch_accounting
