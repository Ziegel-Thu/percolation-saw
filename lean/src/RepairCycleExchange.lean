import RepairPlane

namespace Q23.Repair

/-- Update exactly one physical edge of the actual cycle, preserving its entire
vertex sequence and length. Freshness covers 2-cycles with parallel edge IDs. -/
theorem graphCycle_exchange_at {G : FiniteMultigraph}
    (S : GraphCycle G) (i : Fin S.length) (f : G.Edge) (hf : f ∉ S.edgeSet)
    (hinc : G.Incident f (S.vertex i)
      (S.vertex (cycleNext S.length (by have := S.length_ge_two; omega) i))) :
    ∃ Q : GraphCycle G, Q.length = S.length ∧ Q.vertexSet = S.vertexSet ∧
      Q.edgeSet = (S.edgeSet \ {S.edge i}) ∪ {f} := by
  classical
  let newEdge : Fin S.length → G.Edge := Function.update S.edge i f
  have hnew (j : Fin S.length) (hj : j ≠ i) : newEdge j = S.edge j := by
    simp [newEdge, hj]
  have hnew_i : newEdge i = f := by simp [newEdge]
  have hnew_inj : Function.Injective newEdge := by
    intro j k hjk
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · exact hki.symm
      · have hfk : f = S.edge k := by simpa [hnew_i, hnew k hki] using hjk
        exact (hf ⟨k, hfk.symm⟩).elim
    · by_cases hki : k = i
      · subst k
        have hjf : S.edge j = f := by simpa [hnew_i, hnew j hji] using hjk
        exact (hf ⟨j, hjf⟩).elim
      · apply S.edge_injective
        simpa [hnew j hji, hnew k hki] using hjk
  let Q : GraphCycle G := {
    length := S.length
    length_ge_two := S.length_ge_two
    vertex := S.vertex
    edge := newEdge
    vertex_injective := S.vertex_injective
    edge_injective := hnew_inj
    incidence := by
      intro j
      by_cases hji : j = i
      · subst j
        simpa [hnew_i] using hinc
      · simpa [hnew j hji] using S.incidence j }
  refine ⟨Q, rfl, rfl, ?_⟩
  change Set.range newEdge = (Set.range S.edge \ {S.edge i}) ∪ {f}
  ext e
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hji : j = i
    · right
      subst j
      simpa [hnew_i]
    · left
      refine ⟨⟨j, (hnew j hji).symm⟩, ?_⟩
      intro he
      have he' : newEdge j = S.edge i := he
      exact hji (S.edge_injective ((hnew j hji).symm.trans he'))
  · rintro (⟨⟨j, hj⟩, he⟩ | he)
    · have hji : j ≠ i := by
        intro h
        apply he
        change e = S.edge i
        simpa only [h] using hj.symm
      exact ⟨j, (hnew j hji).trans hj⟩
    · have he' : e = f := he
      subst e
      exact ⟨i, hnew_i⟩

/-- The physical parallel-edge formulation instantiated by the simple-graph
branch; it does not merge two physical identities having the same ends. -/
theorem graphCycle_replace_parallel_edge {G : FiniteMultigraph}
    (S : GraphCycle G) (e f : G.Edge) (he : e ∈ S.edgeSet) (hf : f ∉ S.edgeSet)
    (hparallel : G.Incident f (G.src e) (G.dst e)) :
    ∃ Q : GraphCycle G, Q.length = S.length ∧ Q.vertexSet = S.vertexSet ∧
      Q.edgeSet = (S.edgeSet \ {e}) ∪ {f} := by
  obtain ⟨i, hi⟩ := he
  have hinc : G.Incident f (S.vertex i)
      (S.vertex (cycleNext S.length (by have := S.length_ge_two; omega) i)) := by
    rw [← hi] at hparallel
    rcases S.incidence i with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simpa only [hs, ht] using hparallel
    · have hreverse : G.Incident f
          (S.vertex (cycleNext S.length (by have := S.length_ge_two; omega) i))
          (S.vertex i) := by simpa only [hs, ht] using hparallel
      exact hreverse.symm
  obtain ⟨Q, hlen, hvertices, hedges⟩ := graphCycle_exchange_at S i f hf hinc
  exact ⟨Q, hlen, hvertices, by simpa only [hi] using hedges⟩

/-- The genuine positive-cycle/noncycle-zero-edge parallel branch of §2.2's
simplicity argument: replacing that edge yields another TRUE terminal cycle.
This branch requires no drawing, contraction or already-simple ambient graph. -/
theorem uniqueSpanning_forbids_extra_parallel {G : FiniteMultigraph}
    (T : Set G.Vertex) (S : GraphCycle G) (hunique : UniqueSpanningCycle G T S)
    (e f : G.Edge) (he : e ∈ S.edgeSet) (hf : f ∉ S.edgeSet)
    (hparallel : G.Incident f (G.src e) (G.dst e)) : False := by
  obtain ⟨Q, _hlen, hvertices, hedges⟩ := graphCycle_replace_parallel_edge S e f he hf hparallel
  have hQT : TerminalCycle G T Q := by
    intro t ht
    rw [hvertices]
    exact hunique.1 ht
  have hQeq := hunique.2.2 Q hQT
  have hfQ : f ∈ Q.edgeSet := by
    rw [hedges]
    exact Or.inr (Set.mem_singleton f)
  exact hf (hQeq ▸ hfQ)

end Q23.Repair

#print axioms Q23.Repair.graphCycle_exchange_at
#print axioms Q23.Repair.uniqueSpanning_forbids_extra_parallel
