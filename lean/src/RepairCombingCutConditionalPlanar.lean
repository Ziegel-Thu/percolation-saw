import RepairCombingCutAugmentedCapacity
import RepairCombingCutAnnularNormalizationAugmentedCapacity

namespace Q23.Repair

/-- Exact bounded-river-cut statement, with only the finite simple marked
planar extraction theorem added as a premise. The original graph, cut
depth, count, and retained terminal set are unchanged. -/
theorem annular_bounded_river_cut_of_disk_of_finite_simple_marked_extraction
    (hplanar : FiniteSimpleMarkedPlanarExtraction) (hdisk : LocalDiskIrrelevance)
    (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s)
    (hN : 3 ≤ N) (hsize : G.vertexCount ≤ N)
    (ha : 22 * tau N + 36 ≤ a) (hT : T.Nonempty)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hex : ∃ c : GraphCycle G, TerminalCycle G T c) :
    ∃ S : GraphCycle G, TerminalCycle G T S ∧
      ∃ cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha),
        cut.count ≤ 2 * tau N + 2 ∧
        T ⊆ riverRetainedVertices S cut.river := by
  apply annular_bounded_river_cut_of_disk_of_augmented_capacity
    hdisk N a s G A T R hN hsize ha hT hTout hex
  intro S hST hmin B X O
  exact X.augmented_bags_of_finite_simple_marked_extraction hplanar hdisk O T hT hST hTout hmin N hsize

end Q23.Repair
#print axioms Q23.Repair.annular_bounded_river_cut_of_disk_of_finite_simple_marked_extraction
