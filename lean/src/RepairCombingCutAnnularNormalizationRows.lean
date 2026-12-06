import RepairCombingCutAnnularNormalizationMultiRow

open Set
namespace Q23.Repair
namespace AnnularContactFiber

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

theorem work_row_residual_nonempty (j : Fin a) (hj : 0 < j.val ∧ j.val+1 < a)
    (T : Set G.Vertex) (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion) :
    ((R.circle j).cycle.edgeSet \ S.edgeSet).Nonempty := by
  classical
  by_contra hn
  have hs : (R.circle j).cycle.edgeSet ⊆ S.edgeSet := fun e he => by
    by_contra h
    exact hn ⟨e,he,h⟩
  have heq := graphCycle_edgeSet_eq_of_edgeSet_subset (R.circle j).cycle S hs
  obtain ⟨e,he,_,_,_⟩ := annular_two_positive_seams R T hT hST hout
  exact he.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,heq.symm ▸ he.1⟩⟩)

/-- Uniform loop-aware statement of the actual normalized work row. Every
old residual edge keeps its identity and local trace, including a one-edge
row whose underlying geometric circle is carried by a genuine graph loop. -/
theorem work_row_image_realized (hspan : S.vertexSet = univ) (j : Fin a)
    (hj : 0 < j.val ∧ j.val+1 < a) (T : Set G.Vertex) (hT : T.Nonempty)
    (hST : TerminalCycle G T S) (hout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion) :
    ∃ J : JordanDisk,
      J.boundary = X.map '' (R.circle j).disk.boundary ∧
      J.openDisk = X.map '' (R.circle j).disk.openDisk ∧
      J.closedDisk = X.map '' (R.circle j).disk.closedDisk ∧
      ((∃ e : G.Edge, (R.circle j).cycle.edgeSet \ S.edgeSet = {e} ∧
          (B.annularQuotient hspan).src e = (B.annularQuotient hspan).dst e ∧
          (X.drawing hspan).edgeImage e = J.boundary) ∨
       (∃ C : EmbeddedJordanCycle (X.drawing hspan),
          C.cycle.edgeSet = (R.circle j).cycle.edgeSet \ S.edgeSet ∧ C.disk = J)) := by
  classical
  let E := (R.circle j).cycle.edgeSet \ S.edgeSet
  obtain ⟨e,he⟩ := work_row_residual_nonempty j hj T hT hST hout
  by_cases hs : E = {e}
  · obtain ⟨hl,him,J,hJ,ho,hc⟩ := X.single_residual_row hspan j hj e hs
    exact ⟨J,hJ.trans him,ho,hc,Or.inl ⟨e,hs,hl,hJ.symm⟩⟩
  · have hn : ∃ f ∈ E, e ≠ f := by
      by_contra! h
      apply hs
      ext f
      exact ⟨fun hf => (h f hf).symm,fun hf => (mem_singleton_iff.mp hf).symm ▸ he⟩
    obtain ⟨f,hf,hef⟩ := hn
    obtain ⟨C,hE,hJ,ho,hc⟩ := X.multiple_residual_row hspan j hj ⟨e,he,f,hf,hef⟩
    exact ⟨C.disk,hJ,ho,hc,Or.inr ⟨C,hE,rfl⟩⟩

end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.work_row_image_realized
