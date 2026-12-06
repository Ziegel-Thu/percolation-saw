import RepairCombingCutScopeAssembly
import RepairCombingCutStarBagProjection

open Set SimpleGraph
namespace Q23.Repair
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))

namespace PlacedBandBags
variable {G : FiniteMultigraph} {E : Set G.Edge} {k : ℕ} {J : Type} [PartialOrder J]

/-- Add the final charged seam after all internal cut-vertex gluing.
Its capacity is paid once, and no intermediate articulation is kept
in unrelated bags. -/
def addCommon (A : PlacedBandBags G E k J) (W : Finset G.Vertex) (cap : ℕ)
    (bound : ∀ j, (A.bag j ∪ W).card ≤ cap) : PlacedBandBags G E cap J where
  root := A.root
  offset := A.offset
  depth := A.depth
  depth_strict := A.depth_strict
  depth_lt := A.depth_lt
  ancestors := A.ancestors
  bag j := A.bag j ∪ W
  size := bound
  trace := by
    intro v hv
    by_cases h : v ∈ W
    · refine ⟨A.root.root,Finset.mem_union_right _ h,fun j _ => A.root.least j,?_⟩
      intro j hj z hz hj'
      exact Finset.mem_union_right _ h
    · have e : {j | v ∈ A.bag j ∪ W} = {j | v ∈ A.bag j} := by
        ext j
        simp [h]
      rw [e] at hv ⊢
      exact A.trace v hv
  edge_support := fun e he => by
    obtain ⟨j,h1,h2⟩ := A.edge_support e he
    exact ⟨j,Finset.mem_union_left _ h1,Finset.mem_union_left _ h2⟩

end PlacedBandBags

/-- The exact global consumer for the block-level numerical certificate.
Raw band bags are glued first on actual articulation vertices; then
contract star fibers and charge the physical seam in the final graph.
The leaf certificate can measure the projected capacity directly. -/
theorem projected_band_bags_of_scoped_bound
    {G K : FiniteMultigraph} (H : SimpleGraph G.Vertex) (hc : H.Connected)
    (links : ∀ v w, H.Adj v w ↔ ∃ e, G.Incident e v w)
    (a b anchor : G.Vertex) (rawCap D cap : ℕ)
    (rad : ∀ x, twoRootDistance H a b x ≤ D)
    (P : StarBagProjection K G) (seam : Finset K.Vertex)
    (leaf : RootedScopedBags.LeafSolver G rawCap D
      (fun B => (P.project B ∪ seam).card ≤ cap)) :
    ∃ (J : Type) (order : PartialOrder J) (X : @PlacedBandBags K univ cap J order),
      (∀ j, seam ⊆ X.bag j) ∧ (∀ v, {j | v ∈ X.bag j}.Nonempty) ∧
      ∀ o, P.owner anchor = some o → o ∈ X.bag X.root.root := by
  classical
  letI : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
  let idE : G.Vertex ↪ G.Vertex := Function.Embedding.refl _
  obtain ⟨R⟩ := RootedScopedBags.solveScopes idE leaf a b anchor links hc rad
  letI := R.order
  have scope : scopeEdges G (range idE) = univ := by
    apply eq_univ_of_forall
    intro e
    exact ⟨⟨G.src e,rfl⟩,⟨G.dst e,rfl⟩⟩
  let Y := R.bagData.toAnnular scope (fun v => R.vertex v)
  let Z := P.projectBags Y cap (fun j => (Finset.card_le_card (Finset.subset_union_left)).trans (R.qualified j))
  let A : PlacedBandBags K univ cap R.Node :=
    ⟨R.bagData.root,R.bagData.offset,Z.depth,Z.depth_strict,R.bagData.depth_lt,
      Z.ancestors,Z.bags,Z.capacity,(fun v _ => Z.vertex_support v),(fun e _ => Z.edge_support e)⟩
  let X := A.addCommon seam cap (fun j => R.qualified j)
  refine ⟨R.Node,R.order,X,?_,?_,?_⟩
  · intro j v hv
    exact Finset.mem_union_right _ hv
  · intro v
    obtain ⟨j,hj,_,_⟩ := Z.vertex_support v
    exact ⟨j,Finset.mem_union_left _ hj⟩
  · intro o ho
    exact Finset.mem_union_left _ (P.mem_project.mpr ⟨anchor,R.anchor,ho⟩)

end Q23.Repair
#print axioms Q23.Repair.PlacedBandBags.addCommon
#print axioms Q23.Repair.projected_band_bags_of_scoped_bound
