import RepairCombingCutConditionalProjected

open Set
namespace Q23.Repair

/-- All bag witnesses are automatic from the retained quotient edge labels:
a deleted zero source edge has both endpoints in the same actual branch,
and every other relevant local edge has its original label in the section.
This isolates the purely graph-theoretic data needed from augmentation. -/
theorem AnnularProjectedBags.of_retained_edges
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {S : GraphCycle G} {R : RailedAnnulus A a s}
    (B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S)
    {H : FiniteMultigraph} {k : ℕ} {J : Type*} [PartialOrder J]
    (D : AnnularSectionBags H k J) (w : G.Vertex → H.Vertex)
    (hfiber : ∀ x, (∃ i : Fin B.count, w ⁻¹' {x} = (B.branch i).vertexSet) ∨
      (Disjoint (w ⁻¹' {x}) S.vertexSet ∧ (w ⁻¹' {x}).Subsingleton))
    (hret : ∀ e ∈ annularNormalizationRetained R S, e ∈ A.drawing.localEdges →
      ∃ f : H.Edge, H.src f = w (G.src e) ∧ H.dst f = w (G.dst e)) :
    Nonempty (AnnularProjectedBags B D) := by
  refine ⟨⟨w,hfiber,fun e he hl => ?_⟩⟩
  by_cases hz : e ∈ S.edgeSet ∩ annularWorkZeroEdges R
  · obtain ⟨i,hi⟩ := B.cover_edges e hz
    obtain ⟨j,rfl⟩ := hi
    let P := B.branch i
    let e := P.edge j
    have hends : G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
      rcases P.incidence j with hh | hh
      · exact ⟨⟨_,hh.1.symm⟩,⟨_,hh.2.symm⟩⟩
      · exact ⟨⟨_,hh.1.symm⟩,⟨_,hh.2.symm⟩⟩
    let x := w (G.src e)
    have hx : G.src e ∈ w ⁻¹' {x} := rfl
    have hxd : G.src e ∈ S.vertexSet := B.vertices_on_cycle i hends.1
    obtain ⟨l,hl'⟩ := (hfiber x).resolve_right
      (fun hh => disjoint_left.mp hh.1 hx hxd)
    have heq : i = l := B.annular_branch_eq hends.1 (hl' ▸ hx)
    have hEnd : w (G.dst e) = x :=
      show G.dst e ∈ w ⁻¹' {x} from hl'.symm ▸ (heq ▸ hends.2)
    obtain ⟨j,hj,_,_⟩ := D.vertex_support x
    exact ⟨j,hj,hEnd.symm ▸ hj⟩
  · have h : e ∈ annularNormalizationRetained R S := by
      rcases he with hs|hw
      · exact Or.inl ⟨hs,fun hw => hz ⟨hs,hw⟩⟩
      · exact Or.inr ⟨hw,fun hs => hz ⟨hs,hw⟩⟩
    obtain ⟨f,hs,hf⟩ := hret e h hl
    obtain ⟨j,hj,hj'⟩ := D.edge_support f
    exact ⟨j,hs ▸ hj,hf ▸ hj'⟩

end Q23.Repair
#print axioms Q23.Repair.AnnularProjectedBags.of_retained_edges
