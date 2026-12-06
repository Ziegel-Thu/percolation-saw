import RepairCombingCutConditionalPlanar

open Set
namespace Q23.Repair
/-- The marker is the actual point in the hole. The isolated vertex
of the manuscript is not needed as a graph vertex for the extractor:
the marked disk test still excludes exactly that point. The application
only uses depths at least four. -/
def FiniteSimpleOffDrawingExtractionFromFour : Prop :=
  ∀ (H : FiniteMultigraph) (d : LocalDrawing H), SimpleFiniteGraph H → d.localEdges = Set.univ →
    ∀ (r : ℕ), 4 ≤ r → ∀ u : Plane, u ∉ range d.vertexPoint →
      (∀ e ∈ d.localEdges, u ∉ d.edgeImage e) →
      (∃ (J : Type) (_ : PartialOrder J), Nonempty (AnnularSectionBags H (18*(r+1)+1) J)) ∨
      Nonempty (AnnularMarkedNestedFamily d r u)

namespace AnnularContactFiber
noncomputable section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

/-- No-spanning capacity theorem for the actual locally retained quotient.
The sole remaining planar input is the separately stated marked extractor. -/
theorem augmented_bags_of_off_drawing_extraction_from_four
    (hplanar : FiniteSimpleOffDrawingExtractionFromFour) (hdisk : LocalDiskIrrelevance)
    (O : PendantGraphInput.SpliceOrder B) (T : Set G.Vertex)
    (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    (N : ℕ) (hGN : G.vertexCount ≤ N) :
    ∃ (K : Type) (_ : PartialOrder K),
      Nonempty (AnnularSectionBags (B.augGraph.annularSection X.augLocalRetained) (tau N+1) K) := by
  let A' := X.augAnnulus
  obtain ⟨u,hu,hfresh⟩ := A'.exists_fresh_hole_marker
  let E := annularSimpleEdgeRepresentatives X.augLocalRetained
  have hE : E ⊆ X.augLocalRetained := annularSimpleEdgeRepresentatives_subset _
  have hD : E ⊆ X.augDrawing.localEdges := fun e h => (hE h).2
  let H := B.augGraph.annularSection E
  let d := X.augDrawing.realizedAnnularSection E hD
  have havoid (e : H.Edge) (_ : e ∈ d.localEdges) : u ∉ d.edgeImage e := by
    intro hh
    let f := B.augGraph.annularSectionEdge E e
    have hf := hD f.property
    have heq := X.augDrawing.annularSection_edgeImage E hD e
    have hh' : u ∈ X.augDrawing.edgeImage f.val := heq ▸ hh
    rw [X.augDrawing_edgeImage f.val hf] at hh'
    obtain ⟨p,hp,he⟩ := hh'
    have hu' : u ∈ A.inner.openDisk := hu
    have hcl : u ∈ A.closedRegion := he ▸ (X.preserves_closedRegion p).mpr
      (A.edges_in_annulus _ hf.1 hp)
    exact hcl.2 hu'
  have hr : 4 ≤ diskDepth N := by unfold diskDepth; omega
  rcases hplanar H d (annularSimpleSection_simple _) rfl (diskDepth N) hr u hfresh havoid with h | h
  · obtain ⟨K,hK,⟨D⟩⟩ := h
    letI : PartialOrder K := hK
    exact ⟨K,hK,⟨annularSectionBags_restore_parallel_loops _ D⟩⟩
  · obtain ⟨F⟩ := h
    let L (i : Fin (diskDepth N+1)) := (F.circle i).fromAnnularSection
    let M (i : Fin (diskDepth N+1)) : EmbeddedJordanCycle X.augLocalRetainedDrawing :=
      (L i).intoAnnularSection X.augLocalRetained (fun _ h => h.2)
        ((F.circle i).cycle.fromAnnularSection_edgeSet.trans hE)
    let K : AnnularMarkedNestedFamily X.augLocalRetainedDrawing (diskDepth N) u :=
      ⟨M,F.nested,F.disjoint,F.excludes_marker⟩
    exact (X.augmented_marked_nested_contradiction hdisk O T hT hST hout hmin N hGN u hu K).elim

end
end AnnularContactFiber
/-- Exact bounded-river-cut statement, with only the finite simple marked
planar extraction theorem added as a premise. The original graph, cut
depth, count, and retained terminal set are unchanged. -/
theorem annular_bounded_river_cut_of_disk_of_off_drawing_extraction_from_four
    (hplanar : FiniteSimpleOffDrawingExtractionFromFour) (hdisk : LocalDiskIrrelevance)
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
  exact X.augmented_bags_of_off_drawing_extraction_from_four hplanar hdisk O T hT hST hTout hmin N hsize

end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.augmented_bags_of_off_drawing_extraction_from_four

#print axioms Q23.Repair.annular_bounded_river_cut_of_disk_of_off_drawing_extraction_from_four
