import RepairCombingCutAnnularNormalizationAugmentedDrawing

open Set
namespace Q23.Repair
namespace AnnularContactFiber
noncomputable section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

/-- Exact retained old edge labels, with exterior source edges excluded. -/
def augLocalRetained : Set B.augGraph.Edge :=
  {e | (show G.Edge from e) ∈ annularNormalizationRetained R S ∧ e ∈ X.augDrawing.localEdges}

def augLocalRetainedDrawing : LocalDrawing (B.augGraph.annularSection X.augLocalRetained) :=
  X.augDrawing.realizedAnnularSection _ (fun _ h => h.2)

theorem augLocalRetained_take (e : G.Edge)
    (he : e ∈ S.edgeSet ∪ annularWorkZeroEdges R) (hl : e ∈ A.drawing.localEdges)
    (hn : e ∉ S.edgeSet ∩ annularWorkZeroEdges R) :
    ∃ f : (B.augGraph.annularSection X.augLocalRetained).Edge,
      (B.augGraph.annularSection X.augLocalRetained).src f = B.augVertex (G.src e) ∧
      (B.augGraph.annularSection X.augLocalRetained).dst f = B.augVertex (G.dst e) := by
  have hz : (show B.augGraph.Edge from e) ∈ X.augLocalRetained := by
    refine ⟨?_,hl,hn⟩
    exact he.elim (fun h => Or.inl ⟨h,fun h₁ => hn ⟨h,h₁⟩⟩)
      (fun h => Or.inr ⟨h,fun h₁ => hn ⟨h₁,h⟩⟩)
  let F := B.augGraph.annularSectionEdge X.augLocalRetained
  let f := F.symm ⟨e,hz⟩
  have hf : F f = ⟨e,hz⟩ := F.apply_symm_apply _
  refine ⟨f,?_,?_⟩
  · change B.augVertex (G.src (F f).val) = B.augVertex (G.src e)
    rw [hf]
  · change B.augVertex (G.dst (F f).val) = B.augVertex (G.dst e)
    rw [hf]

theorem augLocalRetainedDrawing_edgeImage
    (e : (B.augGraph.annularSection X.augLocalRetained).Edge) :
    X.augLocalRetainedDrawing.edgeImage e =
      X.map '' A.drawing.edgeImage (B.augGraph.annularSectionEdge X.augLocalRetained e).val := by
  let f := B.augGraph.annularSectionEdge X.augLocalRetained e
  exact (X.augDrawing.annularSection_edgeImage _ (fun _ h => h.2) e).trans
    (X.augDrawing_edgeImage f.val f.property.2)

end
end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.augLocalRetained_take
#print axioms Q23.Repair.AnnularContactFiber.augLocalRetainedDrawing_edgeImage
