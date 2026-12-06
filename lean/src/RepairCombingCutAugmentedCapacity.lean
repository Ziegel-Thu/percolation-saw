import RepairCombingCutProjectedAdapter
import RepairCombingCutAnnularNormalizationAugmentedSection

namespace Q23.Repair
open Set

/-- From bags on exactly the actual locally drawn retained edges of the
augmented quotient, obtain the original-coordinate cut capacity premises.
Off-source vertices are retained as singleton fibres. -/
theorem AnnularContactFiber.projected_bags_of_augmented_local_capacity
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {S : GraphCycle G} {R : RailedAnnulus A a s}
    {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
    (X : AnnularContactFiber B) {k : ℕ} {J : Type*} [PartialOrder J]
    (D : AnnularSectionBags
      (B.augGraph.annularSection X.augLocalRetained) k J) :
    Nonempty (AnnularProjectedBags B D) := by
  apply AnnularProjectedBags.of_retained_edges B D B.augVertex B.augVertex_fibers
  intro e he hl
  have hz : e ∉ S.edgeSet ∩ annularWorkZeroEdges R := by
    rintro ⟨hs,hz⟩
    exact he.elim (fun h => h.2 hz) (fun h => h.2 hs)
  have hU : e ∈ S.edgeSet ∪ annularWorkZeroEdges R :=
    he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  exact X.augLocalRetained_take e hU hl hz

/-- Same inputs and output as the original bounded-cut parent, with the
sole outstanding hypothesis stated as capacity of the true augmented
retained local section for a chosen cheapest source. -/
theorem annular_bounded_river_cut_of_disk_of_augmented_capacity
    (hdisk : LocalDiskIrrelevance)
    (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s)
    (hN : 3 ≤ N) (hsize : G.vertexCount ≤ N)
    (ha : 22 * tau N + 36 ≤ a) (hT : T.Nonempty)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hex : ∃ c : GraphCycle G, TerminalCycle G T c)
    (hcap : ∀ (S : GraphCycle G), TerminalCycle G T S →
      (∀ C : GraphCycle G, TerminalCycle G T C → annularPaidEdgeCount (annularWorkZeroEdges R) S ≤
        annularPaidEdgeCount (annularWorkZeroEdges R) C) →
      ∀ (B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S) (X : AnnularContactFiber B)
        (O : PendantGraphInput.SpliceOrder B), ∃ (J : Type) (inst : PartialOrder J),
          Nonempty (@AnnularSectionBags
            (B.augGraph.annularSection X.augLocalRetained) (tau N+1) J inst)) :
    ∃ S : GraphCycle G, TerminalCycle G T S ∧
      ∃ cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha),
        cut.count ≤ 2 * tau N + 2 ∧ T ⊆ riverRetainedVertices S cut.river := by
  apply annular_bounded_river_cut_of_disk_of_projected_capacity hdisk N a s G A T R hN hsize ha hT hTout hex
  intro S hST hmin B O
  obtain ⟨X⟩ := annular_contact_fiber_exists R B
  obtain ⟨J,inst,⟨D⟩⟩ := hcap S hST hmin B X O
  exact ⟨_,J,inst,D,X.projected_bags_of_augmented_local_capacity D⟩

end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.projected_bags_of_augmented_local_capacity
#print axioms Q23.Repair.annular_bounded_river_cut_of_disk_of_augmented_capacity
