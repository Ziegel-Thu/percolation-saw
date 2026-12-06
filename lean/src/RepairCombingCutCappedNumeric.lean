import RepairCombingCutNativeScopeSolver

open Set SimpleGraph
namespace Q23.Repair
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))

namespace RootedScopedBags
variable {G : FiniteMultigraph} {k D : ℕ}

def setQualification {U : Type} {emb : U ↪ G.Vertex} {u : U}
    {p q : Finset G.Vertex → Prop} (A : RootedScopedBags G U emb k u p)
    (hq : ∀ (B : Finset G.Vertex), B.card ≤ k → q B) :
    RootedScopedBags G U emb k u q := by
  letI := A.order
  exact ⟨A.Node,A.order,A.bagData,A.scope,A.vertex,A.anchor,fun j => hq _ (A.bagData.size j)⟩

theorem leafSolver_setQualification {p q : Finset G.Vertex → Prop}
    (A : LeafSolver G k D p) (hq : ∀ (B : Finset G.Vertex), B.card ≤ k → q B) :
    LeafSolver G k D q := by
  intro U _ e H a b t edges conn rad noCut
  obtain ⟨W⟩ := A U e H a b t edges conn rad noCut
  exact ⟨W.setQualification hq⟩

end RootedScopedBags

/-- Actual clipped-band numerical consumer. There is no theorem-sized
leaf-solver premise: the drawn full support and its actual cap radius
suffice. Every articulation scope is handled by the verified recursion. -/
theorem LocalDrawing.projected_capped_band_bags_of_radius
    {G K : FiniteMultigraph} (d : LocalDrawing G) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (hconn : (LocalDrawing.support G).Connected)
    (a b anchor : G.Vertex) (D L cap : ℕ) (bound : 5*(D+1)+L ≤ cap)
    (rad : ∀ x, twoRootDistance (LocalDrawing.support G) a b x ≤ D)
    (P : StarBagProjection K G) (seam : Finset K.Vertex) (small : seam.card ≤ L) :
    ∃ (J : Type) (order : PartialOrder J) (X : @PlacedBandBags K univ cap J order),
      (∀ j, seam ⊆ X.bag j) ∧ (∀ v, {j | v ∈ X.bag j}.Nonempty) ∧
      ∀ o, P.owner anchor = some o → o ∈ X.bag X.root.root := by
  refine projected_band_bags_of_scoped_bound (LocalDrawing.support G) hconn ?_ a b anchor
    (5*(D+1)) D cap rad P seam ?_
  · intro v w
    change (∃ e, G.Incident e v w ∧ v ≠ w) ↔ ∃ e, G.Incident e v w
    constructor
    · rintro ⟨e,h,_⟩
      exact ⟨e,h⟩
    · rintro ⟨e,h⟩
      refine ⟨e,h,fun eq => ?_⟩
      subst w
      rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact simple.1 e (h1.trans h2.symm)
      · exact simple.1 e (h1.trans h2.symm)
  · apply RootedScopedBags.leafSolver_setQualification (d.native_scoped_leaf_solver simple full D)
    intro s hs
    have hproj := P.project_card_le s
    have hu := Finset.card_union_le (P.project s) seam
    exact hu.trans ((Nat.add_le_add (hproj.trans hs) small).trans bound)

theorem LocalDrawing.projected_capped_band_bags_at_capacity
    {G K : FiniteMultigraph} (d : LocalDrawing G) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (hconn : (LocalDrawing.support G).Connected)
    (a b anchor : G.Vertex) (r : ℕ) (hr : 3 ≤ r)
    (rad : ∀ x, twoRootDistance (LocalDrawing.support G) a b x ≤ 2*r+4)
    (P : StarBagProjection K G) (seam : Finset K.Vertex) (small : seam.card ≤ 4*(r+1)) :
    ∃ (J : Type) (order : PartialOrder J)
      (X : @PlacedBandBags K univ (18*(r+1)+1) J order),
      (∀ j, seam ⊆ X.bag j) ∧ (∀ v, {j | v ∈ X.bag j}.Nonempty) ∧
      ∀ o, P.owner anchor = some o → o ∈ X.bag X.root.root := by
  exact d.projected_capped_band_bags_of_radius simple full hconn a b anchor _ _ _
    (by omega) rad P seam small

theorem LocalDrawing.projected_full_hybrid_band_bags_at_capacity
    {G K : FiniteMultigraph} (d : LocalDrawing G) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (hconn : (LocalDrawing.support G).Connected)
    (a b anchor : G.Vertex) (r : ℕ) (hr : 4 ≤ r)
    (rad : ∀ x, twoRootDistance (LocalDrawing.support G) a b x ≤ 2*r+5)
    (P : StarBagProjection K G) (seam : Finset K.Vertex) (small : seam.card ≤ 4*(r+1)) :
    ∃ (J : Type) (order : PartialOrder J)
      (X : @PlacedBandBags K univ (18*(r+1)+1) J order),
      (∀ j, seam ⊆ X.bag j) ∧ (∀ v, {j | v ∈ X.bag j}.Nonempty) ∧
      ∀ o, P.owner anchor = some o → o ∈ X.bag X.root.root := by
  exact d.projected_capped_band_bags_of_radius simple full hconn a b anchor _ _ _
    (by omega) rad P seam small

end Q23.Repair
#print axioms Q23.Repair.LocalDrawing.projected_capped_band_bags_at_capacity

#print axioms Q23.Repair.LocalDrawing.projected_full_hybrid_band_bags_at_capacity
