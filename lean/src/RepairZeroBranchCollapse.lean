import RepairZeroReductionArcChart
import RepairZeroReductionQuotient
import RepairLinkageClip
import RepairDisjointArcSupport

open Set
namespace Q23.Repair.Normalization
namespace PhysicalPiecePartition

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S)

def physicalBranchImage (x : P.quotientGraph.Vertex) : Set Plane :=
  D.drawing.pathImage (P.branch x)

theorem physicalBranch_edgesLocal (x : P.quotientGraph.Vertex) :
    (P.branch x).edgeSet ⊆ D.drawing.localEdges := by
  intro e he
  obtain ⟨i,hi⟩ := mem_iUnion.mp (P.branch_zero x he).2
  exact (C.circle i).edges_local hi

theorem physicalBranch_image_disjoint {x y : P.quotientGraph.Vertex} (hxy : x ≠ y) :
    Disjoint (P.physicalBranchImage x) (P.physicalBranchImage y) := by
  let L : PathLinkage G := ⟨P.branchCount,P.branch,P.branch_disjoint⟩
  exact L.pathImage_disjoint D.drawing hxy

private theorem branchPath_contains_src {G : FiniteMultigraph}
    (p : GraphPath G) {e : G.Edge} (he : e ∈ p.edgeSet) : G.src e ∈ p.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases p.incidence i with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨i.castSucc,ha.symm⟩
  · exact ⟨i.succ,ha.symm⟩

private theorem branchCircle_contains_src {G : FiniteMultigraph}
    (p : GraphCycle G) {e : G.Edge} (he : e ∈ p.edgeSet) : G.src e ∈ p.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases p.incidence i with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨i,ha.symm⟩
  · exact ⟨_,ha.symm⟩

/-- Every nontrivial actual branch lies entirely on one of the specified
input circles, both at its physical vertices and at its original edges. -/
theorem nontrivial_branch_in_one_circle (x : P.quotientGraph.Vertex)
    (hx : 0 < (P.branch x).length) :
    ∃ i : Fin r, (P.branch x).vertexSet ⊆ (C.circle i).cycle.vertexSet ∧
      (P.branch x).edgeSet ⊆ (C.circle i).cycle.edgeSet := by
  let e := (P.branch x).edge ⟨0,hx⟩
  have he : e ∈ (P.branch x).edgeSet := ⟨_,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (P.branch_zero x he).2
  have hs := P.branch_in_circle_of_contact x i (branchPath_contains_src _ he)
    (branchCircle_contains_src _ hi)
  refine ⟨i,hs,?_⟩
  intro f hf
  obtain ⟨j,hj⟩ := mem_iUnion.mp (P.branch_zero x hf).2
  have h : i = j := by
    by_contra hn
    exact disjoint_left.mp (C.vertices_disjoint i j hn) (hs (branchPath_contains_src _ hf))
      (branchCircle_contains_src _ hj)
  exact h.symm ▸ hj

/-- An actual supported proper collapse of the original zero branches.
The open support is explicit: choosing it as the ambient open disk requires
a separate strict-containment justification, not assumed by the parent. -/
theorem physicalBranchCollapse_exists (U K : Set Plane) (hU : IsOpen U) (hK : IsClosed K)
    (hsupport : ∀ x, 0 < (P.branch x).length → P.physicalBranchImage x ⊆ U \ K) :
    ∃ f : Plane → Plane, Continuous f ∧ IsProperMap f ∧ Function.Surjective f ∧
      (∀ x ∈ Uᶜ ∪ K, f x = x) ∧
      ∀ x y, f x = f y ↔ x = y ∨
        ∃ i, x ∈ P.physicalBranchImage i ∧ y ∈ P.physicalBranchImage i := by
  classical
  letI : Fintype P.quotientGraph.Vertex := inferInstanceAs (Fintype (Fin P.branchCount))
  let W (x : P.quotientGraph.Vertex) : Set Plane :=
    if 0 < (P.branch x).length then U \ K else univ
  have hc (x : P.quotientGraph.Vertex) : IsClosed (P.physicalBranchImage x) :=
    D.drawing.pathImage_isClosed _ (P.physicalBranch_edgesLocal x)
  have ho (x : P.quotientGraph.Vertex) : IsOpen (W x) := by
    unfold W
    split_ifs
    · exact hU.sdiff hK
    · exact isOpen_univ
  have hsub (x : P.quotientGraph.Vertex) : P.physicalBranchImage x ⊆ W x := by
    unfold W
    split_ifs with hx
    · exact hsupport x hx
    · exact subset_univ _
  have positive (x : P.quotientGraph.Vertex) (h : ¬ (P.physicalBranchImage x).Subsingleton) :
      0 < (P.branch x).length := by
    by_contra hn
    have h' : P.physicalBranchImage x = {D.drawing.vertexPoint (P.branch x).start} :=
      D.drawing.pathImage_eq_singleton_of_length_zero (P.branch x) (by omega)
    exact h (h'.symm ▸ subsingleton_singleton)
  have keep (x : P.quotientGraph.Vertex) (hx : ¬ (P.physicalBranchImage x).Subsingleton) :
      Disjoint (W x) (Uᶜ ∪ K) := by
    unfold W
    rw [if_pos (positive x hx)]
    apply disjoint_left.mpr
    intro p hp h
    exact h.elim (fun h => h hp.1) hp.2
  have chart (x : P.quotientGraph.Vertex) (hx : ¬ (P.physicalBranchImage x).Subsingleton)
      (V : Set Plane) (hV : IsOpen V) (hsub' : P.physicalBranchImage x ⊆ V) :
      ∃ e : Plane ≃ₜ Plane, ∃ ε > 0,
        e '' P.physicalBranchImage x = horizontalCollapseArc ∧
          e ⁻¹' (Icc (-(1+ε)) (1+ε) ×ˢ Icc (-ε) ε) ⊆ V := by
    obtain ⟨i,hiV,hiE⟩ := P.nontrivial_branch_in_one_circle x (positive x hx)
    obtain ⟨e,ε,hε,he,htube⟩ :=
      (C.circle i).exists_physical_branch_arc_chart (P.branch x) (positive x hx) hiV hiE hV hsub'
    refine ⟨e,ε,hε,he,?_⟩
    have hneg : -(1+ε) = -1-ε := by ring
    intro z hz
    apply htube
    change (e z).1 ∈ Icc (-1-ε) (1+ε) ∧ (e z).2 ∈ Icc (-ε) ε
    change (e z).1 ∈ Icc (-(1+ε)) (1+ε) ∧ (e z).2 ∈ Icc (-ε) ε at hz
    rw [hneg] at hz
    exact hz
  obtain ⟨f,hf,hproper,hsur,_,hfixed,hfib⟩ :=
    exists_collapse_of_finite_arc_charts P.physicalBranchImage W (Uᶜ ∪ K)
      hc ho hsub (fun _ _ h => P.physicalBranch_image_disjoint h) keep chart
  exact ⟨f,hf,hproper,hsur,hfixed,hfib⟩

#print axioms physicalBranch_image_disjoint
#print axioms nontrivial_branch_in_one_circle
#print axioms physicalBranchCollapse_exists
end PhysicalPiecePartition
end Q23.Repair.Normalization
