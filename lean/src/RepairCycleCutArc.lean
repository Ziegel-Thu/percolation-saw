import RepairCycleCutIndex

namespace Q23.Repair

/-- Abstract paths below retain the original edge identity S.edge j. -/
theorem graphCycle_forward_arc {G : FiniteMultigraph} (S : GraphCycle G)
    (a b : Fin S.length) (hab : a ≠ b) :
    ∃ p : GraphPath G,
      p.length = cycleForwardDistance S.length a b ∧ 0 < p.length ∧
      p.start = S.vertex a ∧ p.finish = S.vertex b ∧
      p.vertexSet = {v | ∃ j : Fin S.length, v = S.vertex j ∧
        cycleForwardDistance S.length a j ≤ cycleForwardDistance S.length a b} ∧
      p.edgeSet = {e | ∃ j : Fin S.length, e = S.edge j ∧
        cycleForwardDistance S.length a j < cycleForwardDistance S.length a b} := by
  obtain ⟨I⟩ := cycleArcIndex_exists S.length a b hab
  let p : GraphPath G := {
    length := cycleForwardDistance S.length a b
    vertex := fun i => S.vertex (I.index i)
    edge := fun i => S.edge (I.index i.castSucc)
    vertex_injective := S.vertex_injective.comp I.injective
    incidence := by
      intro i
      rw [I.step]
      exact S.incidence (I.index i.castSucc) }
  refine ⟨p, rfl, I.distance_pos, ?_, ?_, ?_, ?_⟩
  · change S.vertex (I.index 0) = S.vertex a
    rw [I.first]
  · change S.vertex (I.index (Fin.last _)) = S.vertex b
    rw [I.last]
  · ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨I.index i, rfl, (I.vertex_range _).1 ⟨i, rfl⟩⟩
    · rintro ⟨j, rfl, hj⟩
      obtain ⟨i, hi⟩ := (I.vertex_range j).2 hj
      exact ⟨i, congrArg S.vertex hi⟩
  · ext e
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨I.index i.castSucc, rfl, (I.edge_range _).1 ⟨i, rfl⟩⟩
    · rintro ⟨j, rfl, hj⟩
      obtain ⟨i, hi⟩ := (I.edge_range j).2 hj
      exact ⟨i, congrArg S.edge hi⟩


end Q23.Repair
#print axioms Q23.Repair.graphCycle_forward_arc
