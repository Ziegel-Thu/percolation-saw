import RepairCombingData
import RepairDiskStatement
import RepairCombingCutPhysicalBlockAssembly

namespace Q23.Repair

/-- Manuscript §3, steps 1–3: zero-cost normalization, treewidth of the LOCAL
annular section, and bramble bounds on caps and whole transverse arcs.

The output is a concrete cut of a cycle in the original graph.  It neither
selects supplied rails nor assumes a replacement-cycle conclusion.  In a later
decomposition the annular normalization must allow self-loop work-circle
images; the disk-only normalization structures cannot simply be substituted.
-/
theorem annular_bounded_river_cut_of_disk (hdisk : LocalDiskIrrelevance)
    (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s)
    (hN : 3 ≤ N) (hsize : G.vertexCount ≤ N)
    (ha : 22 * tau N + 36 ≤ a) (hT : T.Nonempty)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hex : ∃ c : GraphCycle G, TerminalCycle G T c) :
    ∃ S : GraphCycle G, TerminalCycle G T S ∧
      ∃ cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha),
        cut.count ≤ 2 * tau N + 2 ∧
        T ⊆ riverRetainedVertices S cut.river :=
  annular_bounded_river_cut_of_disk_from_tight_blocks
    actual_tight_twoConnected_marked_alternative physical_block_reduction
    hdisk N a s G A T R hN hsize ha hT hTout hex

end Q23.Repair

#print axioms Q23.Repair.annular_bounded_river_cut_of_disk
