import RepairCycleCutArc
import RepairCycleCutSupport

namespace Q23.Repair

/-- Actual six-path producer from original cycle, not an abstract family premise. -/
theorem graphCycle_cut_at_six {G : FiniteMultigraph} (S : GraphCycle G)
    (O : SixCutOrder S) : Nonempty (SixCutArcs S O) := by
  classical
  have hne (i : Fin 6) : O.position i ≠ O.position (sixCutNext i) := by
    intro h
    have hidx := O.increasing.injective h
    have hh := congrArg Fin.val hidx
    simp only [sixCutNext, cycleNext] at hh
    omega
  have hex := fun i => graphCycle_forward_arc S (O.position i)
    (O.position (sixCutNext i)) (hne i)
  choose P hlen hpos hstart hfinish hvertex hedge using hex
  exact ⟨⟨P, hlen, hpos, hstart, hfinish, hvertex, hedge⟩⟩

theorem graphCycle_six_cut_support {G : FiniteMultigraph} (S : GraphCycle G)
    (O : SixCutOrder S) (A : SixCutArcs S O) :
    S.edgeSet = {e | ∃ i, e ∈ (A.path i).edgeSet} ∧
    S.vertexSet = {v | ∃ i, v ∈ (A.path i).vertexSet} := by
  constructor
  · ext e
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi, _⟩ := sixCut_halfopen_partition S.length O.position O.increasing j
      exact ⟨i, by rw [A.edge_exact]; exact ⟨j, rfl, hi⟩⟩
    · rintro ⟨i, hi⟩
      rw [A.edge_exact] at hi
      obtain ⟨j, rfl, _⟩ := hi
      exact ⟨j, rfl⟩
  · ext v
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi, _⟩ := sixCut_halfopen_partition S.length O.position O.increasing j
      exact ⟨i, by rw [A.vertex_exact]; exact ⟨j, rfl, hi.le⟩⟩
    · rintro ⟨i, hi⟩
      rw [A.vertex_exact] at hi
      obtain ⟨j, rfl, _⟩ := hi
      exact ⟨j, rfl⟩

end Q23.Repair

#print axioms Q23.Repair.graphCycle_cut_at_six
#print axioms Q23.Repair.graphCycle_six_cut_support
