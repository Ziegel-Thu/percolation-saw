import RepairNormalizationData

namespace Q23.Repair

/-- Every physical edge on a genuine simple multigraph cycle has distinct endpoints;
length two with two different parallel identities is allowed. -/
theorem graphCycle_edge_endpoints_ne {G : FiniteMultigraph} (S : GraphCycle G)
    (e : G.Edge) (he : e ∈ S.edgeSet) : G.src e ≠ G.dst e := by
  intro hloop
  obtain ⟨i, rfl⟩ := he
  have hv : S.vertex i = S.vertex
      (cycleNext S.length (by have := S.length_ge_two; omega) i) := by
    rcases S.incidence i with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact hs.symm.trans (hloop.trans ht)
    · exact ht.symm.trans (hloop.symm.trans hs)
  have hidx := congrArg Fin.val (S.vertex_injective hv)
  change i.val = (i.val + 1) % S.length at hidx
  have hlen := S.length_ge_two
  have hi := i.isLt
  by_cases hlt : i.val + 1 < S.length
  · rw [Nat.mod_eq_of_lt hlt] at hidx
    omega
  · have heq : i.val + 1 = S.length := by omega
    rw [heq, Nat.mod_self] at hidx
    omega

/-- All retained quotient edges lie on real cycles, hence cannot be loops. -/
theorem normalization_no_loops {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {r : ℕ} {C : NestedJordanCycles D r} {S : GraphCycle G}
    {v : G.Vertex} (R : LocalZeroCostReduction D T r C S v) :
    ∀ e : R.graph.Edge, R.graph.src e ≠ R.graph.dst e := by
  intro e
  rcases R.images.no_extra_edges e with he | ⟨i, hi⟩
  · exact graphCycle_edge_endpoints_ne R.cycle e he
  · exact graphCycle_edge_endpoints_ne (R.circles.circle i).cycle e hi

end Q23.Repair

#print axioms Q23.Repair.graphCycle_edge_endpoints_ne
#print axioms Q23.Repair.normalization_no_loops
