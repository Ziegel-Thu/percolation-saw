import RepairCombingCutAnnularNormalizationAugmentedMarked

open Set
namespace Q23.Repair
namespace AnnularContactFiber
noncomputable section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

/-- No-spanning capacity theorem for the actual locally retained quotient.
The sole remaining planar input is the separately stated marked extractor. -/
theorem augmented_bags_of_finite_simple_marked_extraction
    (hplanar : FiniteSimpleMarkedPlanarExtraction) (hdisk : LocalDiskIrrelevance)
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
  let d' := d.withAnnularMarker u hfresh havoid
  have hmarker : d'.vertexPoint H.annularMarker = u := by
    change Fin.lastCases (motive := fun _ => Plane) u d.vertexPoint (Fin.last H.vertexCount) = u
    exact @Fin.lastCases_last H.vertexCount (fun _ => Plane) u d.vertexPoint
  have hr : 0 < diskDepth N := by unfold diskDepth; omega
  rcases hplanar H.addAnnularMarker d' (annularSimpleSection_simple _).addAnnularMarker
      rfl (diskDepth N) hr H.annularMarker with h | h
  · obtain ⟨K,hK,⟨D⟩⟩ := h
    letI : PartialOrder K := hK
    exact ⟨K,hK,⟨annularSectionBags_restore_parallel_loops _ D.dropAnnularMarker⟩⟩
  · obtain ⟨F⟩ := h
    have hdis (i j : Fin (diskDepth N + 1)) (hne : i ≠ j) :
        Disjoint ((F.circle i).cycle.dropAnnularMarker.vertexSet)
          ((F.circle j).cycle.dropAnnularMarker.vertexSet) := by
      apply Set.disjoint_left.mpr
      intro v hvi hvj
      obtain ⟨p,hp⟩ := hvi
      obtain ⟨q,hq⟩ := hvj
      have vi : v.castSucc ∈ (F.circle i).cycle.vertexSet := by
        refine ⟨p,?_⟩
        rw [← (F.circle i).cycle.dropAnnularMarker_castSucc p,hp]
      have vj : v.castSucc ∈ (F.circle j).cycle.vertexSet := by
        refine ⟨q,?_⟩
        rw [← (F.circle j).cycle.dropAnnularMarker_castSucc q,hq]
      exact Set.disjoint_left.mp (F.disjoint i j hne) vi vj
    have hEx : u ∉ (F.circle (Fin.last (diskDepth N))).disk.closedDisk := by
      intro hh
      apply F.excludes_marker
      exact Eq.mpr (congrArg (fun x : Plane => x ∈ (F.circle (Fin.last (diskDepth N))).disk.closedDisk) hmarker) hh
    let L (i : Fin (diskDepth N+1)) := (F.circle i).dropAnnularMarker.fromAnnularSection
    let M (i : Fin (diskDepth N+1)) : EmbeddedJordanCycle X.augLocalRetainedDrawing :=
      (L i).intoAnnularSection X.augLocalRetained (fun _ h => h.2)
        ((F.circle i).cycle.dropAnnularMarker.fromAnnularSection_edgeSet.trans hE)
    let K : AnnularMarkedNestedFamily X.augLocalRetainedDrawing (diskDepth N) u :=
      ⟨M,F.nested,hdis,hEx⟩
    exact (X.augmented_marked_nested_contradiction hdisk O T hT hST hout hmin N hGN u hu K).elim

end
end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.augmented_bags_of_finite_simple_marked_extraction
