import RepairCombingCutInnerNormalizedBags
import RepairCombingCutAnnularNormalizationRiverBound
import RepairCombingCutTwoMarks
import RepairDiskStatement

open Set
namespace Q23.Repair

/-- Step 3 in the original annulus: the only numerical input is capacity
of the actual retained normalized section of the chosen cheapest cycle. -/
theorem annular_bounded_river_cut_of_fixed_normalized_bags
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (N : ℕ) (ha : 22*tau N+36 ≤ a)
    {S : GraphCycle G} (T : Set G.Vertex) (hT : T.Nonempty)
    (hST : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S} (X : AnnularContactFiber B)
    (hspan : S.vertexSet = univ) (O : PendantGraphInput.SpliceOrder B)
    {J : Type*} [PartialOrder J]
    (D : AnnularSectionBags ((B.annularQuotient hspan).annularSection (X.localRetained hspan)) (tau N+1) J) :
    ∃ cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha),
      cut.count ≤ 2*tau N+2 ∧ T ⊆ riverRetainedVertices S cut.river := by
  have hw : 4 ≤ a := by omega
  apply annular_bounded_river_cut_of_physical_estimates_complete R hw S N ha T hT hST hTout
  · have hh := X.transverse_count_le_double_of_normalized_bags (hw := hw) hspan O D (by omega)
    omega
  · intro P hCap
    have hfit : 2*(2*(tau N+1)+2)+2 ≤ a := by omega
    have he : 2*(tau N+1)+2 = 2*tau N+4 := by omega
    have he' : R.toWeakRailedAnnulus.trimClosed (2*(tau N+1)+2) hfit =
        R.toWeakRailedAnnulus.trimClosed (2*tau N+4) (combing_cut_fit N a ha) := by
      unfold WeakRailedAnnulus.trimClosed
      have h₁ : R.toWeakRailedAnnulus.trimOuterIndex (2*(tau N+1)+2) hfit =
          R.toWeakRailedAnnulus.trimOuterIndex (2*tau N+4) (combing_cut_fit N a ha) := Fin.ext he
      have h₂ : R.toWeakRailedAnnulus.trimInnerIndex (2*(tau N+1)+2) hfit =
          R.toWeakRailedAnnulus.trimInnerIndex (2*tau N+4) (combing_cut_fit N a ha) := by
        apply Fin.ext
        change a-1-(2*(tau N+1)+2) = a-1-(2*tau N+4)
        rw [he]
      rw [h₁,h₂]
    rw [← he']
    rcases hCap with ⟨hs,hf⟩ | ⟨hs,hf⟩
    · exact AnnularOuterSide.no_deep_outer_cap_of_normalized_bags X hspan O D T hT hST hTout hmin
        hfit (AnnularOuterSide.of_outer_piece P hs hf)
    · exact AnnularActivePiece.no_deep_inner_cap_of_normalized_bags X hspan O D T hT hST hTout hmin
        hfit P hs hf

/-- Same cut output as the original declaration for an arbitrary finite graph,
conditional on a cheapest spanning source and the capacity of the actual
normalized retained section. The spanning condition reflects the domain
of the current quotient, not a consequence of minimum paid cost. -/
theorem annular_bounded_river_cut_of_disk_of_spanning_normalized_capacity
    (hdisk : LocalDiskIrrelevance)
    (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s)
    (hN : 3 ≤ N) (hsize : G.vertexCount ≤ N)
    (ha : 22 * tau N + 36 ≤ a) (hT : T.Nonempty)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hex : ∃ c : GraphCycle G, TerminalCycle G T c)
    (hspanOfMin : ∀ S : GraphCycle G, TerminalCycle G T S →
      (∀ C : GraphCycle G, TerminalCycle G T C → annularPaidEdgeCount (annularWorkZeroEdges R) S ≤
        annularPaidEdgeCount (annularWorkZeroEdges R) C) → S.vertexSet = univ)
    (hnorm : ∀ (S : GraphCycle G) (hST : TerminalCycle G T S),
      (∀ C : GraphCycle G, TerminalCycle G T C → annularPaidEdgeCount (annularWorkZeroEdges R) S ≤
        annularPaidEdgeCount (annularWorkZeroEdges R) C) →
      ∀ (B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S) (X : AnnularContactFiber B)
        (hspan : S.vertexSet = univ) (O : PendantGraphInput.SpliceOrder B),
        ∃ (J : Type) (inst : PartialOrder J),
          Nonempty (@AnnularSectionBags ((B.annularQuotient hspan).annularSection (X.localRetained hspan))
            (tau N+1) J inst)) :
    ∃ S : GraphCycle G, TerminalCycle G T S ∧
      ∃ cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha),
        cut.count ≤ 2 * tau N + 2 ∧ T ⊆ riverRetainedVertices S cut.river := by
  obtain ⟨S,hST,hmin⟩ := exists_annular_cheapest_terminal_cycle T (annularWorkZeroEdges R) hex
  have hspan := hspanOfMin S hST hmin
  obtain ⟨B,⟨O⟩⟩ := annular_contact_partition_exists R T hT hST hTout
  obtain ⟨X⟩ := annular_contact_fiber_exists R B
  obtain ⟨J,inst,⟨D⟩⟩ := hnorm S hST hmin B X hspan O
  exact ⟨S,hST,annular_bounded_river_cut_of_fixed_normalized_bags R N ha T hT hST hTout hmin X hspan O D⟩

end Q23.Repair
#print axioms Q23.Repair.annular_bounded_river_cut_of_fixed_normalized_bags
#print axioms Q23.Repair.annular_bounded_river_cut_of_disk_of_spanning_normalized_capacity
