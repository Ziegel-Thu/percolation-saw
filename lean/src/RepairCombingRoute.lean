import RepairCombingData
import RepairPositiveRiverFullProof

namespace Q23.Repair

/-- Step 4 when no transverse arc remains.  The retained graph includes every
cycle vertex, so the conclusion excludes isolated contacts as well as edges. -/
theorem annular_straighten_zero_rivers
    (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s)
    (ha : 22 * tau N + 36 ≤ a)
    (S : GraphCycle G) (hS : TerminalCycle G T S)
    (cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha))
    (hzero : cut.count = 0) :
    ∃ S₁ : GraphCycle G, TerminalCycle G T S₁ ∧
      riverRetainedEdges S cut.river ⊆ S₁.edgeSet ∧
      ∃ selected : Finset (Fin s), selected.card = cut.count ∧
        StraightInBand R (8 * tau N + 10) (combing_route_fit N a ha) S₁ selected := by
  classical
  letI : IsEmpty (Fin cut.count) := ⟨fun i => by have := i.isLt; omega⟩
  have hv : riverRetainedVertices S cut.river = S.vertexSet := by
    simp [riverRetainedVertices]
  have he : riverRetainedEdges S cut.river = S.edgeSet := by
    simp [riverRetainedEdges]
  have hdis := cut.retained_avoids_trim
  rw [hv, he] at hdis
  change Disjoint (A.drawing.cycleImage S)
    (R.toWeakRailedAnnulus.trimClosed (2 * tau N + 4) (combing_cut_fit N a ha)) at hdis
  have hsub : R.toWeakRailedAnnulus.trimOpen (8 * tau N + 10) (combing_route_fit N a ha) ⊆
      R.toWeakRailedAnnulus.trimClosed (2 * tau N + 4) (combing_cut_fit N a ha) :=
    (combing_trimOpen_mono R _ _ (combing_cut_fit N a ha) (combing_route_fit N a ha)
      (by omega)).trans (combing_trimOpen_subset_trimClosed R _ (combing_cut_fit N a ha))
  have hempty : A.drawing.cycleImage S ∩
      R.toWeakRailedAnnulus.trimOpen (8 * tau N + 10) (combing_route_fit N a ha) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hdis hx.1 (hsub hx.2)
  refine ⟨S, hS, ?_, ∅, by simp [hzero], ?_⟩
  · rw [he]
  · simpa [StraightInBand] using hempty

/-- The nonempty routing obligation.  This is the strict subgraph/Menger/
ordered-pairing part of step 4; the zero-river case is proved separately. -/
theorem annular_straighten_positive_rivers
    (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s)
    (ha : 22 * tau N + 36 ≤ a) (hs : 4 * tau N + 4 ≤ s)
    (S : GraphCycle G) (hS : TerminalCycle G T S)
    (cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha))
    (hpositive : 0 < cut.count) (hcount : cut.count ≤ 2 * tau N + 2)
    (hTretained : T ⊆ riverRetainedVertices S cut.river) :
    ∃ S₁ : GraphCycle G, TerminalCycle G T S₁ ∧
      riverRetainedEdges S cut.river ⊆ S₁.edgeSet ∧
      ∃ selected : Finset (Fin s), selected.card = cut.count ∧
        StraightInBand R (8 * tau N + 10) (combing_route_fit N a ha) S₁ selected := by
  exact annular_straighten_positive_rivers_verified N a s G A T R ha hs S hS cut hpositive hcount hTretained

/-- Manuscript §3, step 4: route WHOLE transverse arcs, keeping the precisely
defined retained subgraph.  The strict routing subgraphs, split roots, Menger
paths, ordered annular pairing and actual cycle splicing remain obligations.
This child produces at most 2τ+2 rails, not the parent's at-most-two result.
-/
theorem annular_straighten_bounded_rivers
    (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s)
    (ha : 22 * tau N + 36 ≤ a) (hs : 4 * tau N + 4 ≤ s)
    (S : GraphCycle G) (hS : TerminalCycle G T S)
    (cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha))
    (hcount : cut.count ≤ 2 * tau N + 2)
    (hTretained : T ⊆ riverRetainedVertices S cut.river) :
    ∃ S₁ : GraphCycle G, TerminalCycle G T S₁ ∧
      riverRetainedEdges S cut.river ⊆ S₁.edgeSet ∧
      ∃ selected : Finset (Fin s), selected.card = cut.count ∧
        StraightInBand R (8 * tau N + 10) (combing_route_fit N a ha) S₁ selected := by
  by_cases hzero : cut.count = 0
  · exact annular_straighten_zero_rivers N a s G A T R ha S hS cut hzero
  · exact annular_straighten_positive_rivers N a s G A T R ha hs S hS cut
      (Nat.pos_of_ne_zero hzero) hcount hTretained

end Q23.Repair

#print axioms Q23.Repair.annular_straighten_bounded_rivers
#print axioms Q23.Repair.annular_straighten_zero_rivers
