import RepairCombingCutAnnularNormalizationAssembly

open Set
namespace Q23.Repair
namespace AnnularContactFiber
noncomputable section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

def localRetained (hspan : S.vertexSet = univ) : Set (B.annularQuotient hspan).Edge :=
  {e | (show G.Edge from e) ∈ annularNormalizationRetained R S ∧
    e ∈ (X.drawing hspan).localEdges}

/-- The actual local retained union, NOT all edges of the old multigraph.
Vertices include isolated images and loop attachment points. -/
def localRetainedDrawing (hspan : S.vertexSet = univ) :
    LocalDrawing ((B.annularQuotient hspan).annularSection (X.localRetained hspan)) :=
  (X.drawing hspan).realizedAnnularSection _ (fun _ h => h.2)

theorem localRetained_edgeImage (hspan : S.vertexSet = univ)
    (e : ((B.annularQuotient hspan).annularSection (X.localRetained hspan)).Edge) :
    (X.localRetainedDrawing hspan).edgeImage e =
      X.map '' A.drawing.edgeImage ((B.annularQuotient hspan).annularSectionEdge _ e).val := by
  let f := (B.annularQuotient hspan).annularSectionEdge (X.localRetained hspan) e
  exact ((X.drawing hspan).annularSection_edgeImage _ (fun e he => he.2) e).trans
    (X.drawing_edgeImage_eq _ f.val f.property.2)

theorem localRetained_edgeImage_subset_closedRegion (hspan : S.vertexSet = univ)
    (e : ((B.annularQuotient hspan).annularSection (X.localRetained hspan)).Edge) :
    (X.localRetainedDrawing hspan).edgeImage e ⊆ A.closedRegion := by
  rw [X.localRetained_edgeImage]
  let f := (B.annularQuotient hspan).annularSectionEdge (X.localRetained hspan) e
  have hf : (show G.Edge from f.val) ∈ A.drawing.localEdges := f.property.2.1
  rintro _ ⟨p,hp,rfl⟩
  exact (X.preserves_closedRegion p).mpr (A.edges_in_annulus _ hf hp)

theorem residual_row_in_localRetained (hspan : S.vertexSet = univ) (j : Fin a)
    (hj : 0 < j.val ∧ j.val+1 < a) (e : G.Edge)
    (he : e ∈ (R.circle j).cycle.edgeSet \ S.edgeSet) :
    e ∈ X.localRetained hspan :=
  ⟨Or.inr ⟨mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,he.1⟩⟩,he.2⟩,
    (R.circle j).edges_local he.1,fun h => he.2 h.1⟩

end
end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.localRetained_edgeImage_subset_closedRegion
#print axioms Q23.Repair.AnnularContactFiber.residual_row_in_localRetained
