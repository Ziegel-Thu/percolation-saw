import RepairCombingCutActualTwoConnectedExtraction
import RepairCombingCutFinitePlacedFromAnnular

open Set
namespace Q23.Repair

/-- One bag slot is reserved for the actual articulation anchor during
gluing. This is paid by the numerical slack of the two-connected proof,
not by increasing the final bound or altering the marked nest output. -/
def TightTwoConnectedMarkedAlternative : Prop :=
  ∀ (G : FiniteMultigraph) (d : LocalDrawing G), SimpleFiniteGraph G → d.localEdges = univ →
    d.asPlaneGraph.IsTwoConnected → ∀ r : ℕ, 4 ≤ r → ∀ mark : Plane,
      mark ∉ d.graphImage univ d.localEdges →
    (∃ (J : Type) (_ : PartialOrder J), Nonempty (AnnularSectionBags G (18*(r+1)) J)) ∨
      Nonempty (AnnularMarkedNestedFamily d r mark)

def OffDrawingBlockReduction : Prop :=
  TightTwoConnectedMarkedAlternative → FiniteSimpleOffDrawingExtractionFromFour

theorem capped_band_has_one_bag_slot_spare (r : ℕ) (hr : 4 ≤ r) :
    5*(2*r+5+1)+4*(r+1)+1 ≤ 18*(r+1)+1 := by omega

/-- Exact original cut from the two proposed block leaves: the only
extra local requirement is the one slot for an articulation anchor. -/
theorem annular_bounded_river_cut_of_disk_from_tight_blocks
    (tight : TightTwoConnectedMarkedAlternative) (reduce : OffDrawingBlockReduction)
    (hdisk : LocalDiskIrrelevance)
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
  annular_bounded_river_cut_of_disk_of_off_drawing_extraction_from_four
    (reduce tight) hdisk N a s G A T R hN hsize ha hT hTout hex

end Q23.Repair
#print axioms Q23.Repair.capped_band_has_one_bag_slot_spare
#print axioms Q23.Repair.annular_bounded_river_cut_of_disk_from_tight_blocks
