import RepairCombingCutPhysicalBlockSolver
import Mathlib.Data.Sigma.Order

open Set SimpleGraph
namespace Q23.Repair
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

private theorem component_incidence {G : FiniteMultigraph} (simple : SimpleFiniteGraph G)
    (c : (LocalDrawing.support G).ConnectedComponent) (x y : c) :
    c.toSimpleGraph.Adj x y ↔ ∃ e, G.Incident e x.val y.val := by
  change (∃ e, G.Incident e x.val y.val ∧ x.val ≠ y.val) ↔ _
  constructor
  · rintro ⟨e,h,_⟩
    exact ⟨e,h⟩
  · rintro ⟨e,h⟩
    refine ⟨e,h,?_⟩
    intro eq
    rcases h with h|h
    · exact simple.1 e (h.1.trans (eq.trans h.2.symm))
    · exact simple.1 e (h.1.trans (eq.symm.trans h.2.symm))

/-- The final forest of bags is the disjoint sum of the actual connected
components. The ancestor relation stays within one component. -/
theorem physical_block_reduction : OffDrawingBlockReduction := by
  classical
  intro tight G d simple full r hr mark noV noE
  by_cases hnest : Nonempty (AnnularMarkedNestedFamily d r mark)
  · exact Or.inr hnest
  left
  have off : mark ∉ d.graphImage univ d.localEdges := by
    rintro (⟨v,_,hv⟩ | h)
    · exact noV ⟨v,hv⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨he,hx⟩ := mem_iUnion.mp he
      exact noE e he hx
  let H := LocalDrawing.support G
  let anchor (c : H.ConnectedComponent) : c :=
    Classical.choice c.connected_toSimpleGraph.nonempty
  let emb (c : H.ConnectedComponent) : c ↪ G.Vertex := Function.Embedding.subtype _
  let cap := 18*(r+1)+1
  have has (c : H.ConnectedComponent) :
      Nonempty (RootedScopedBags G c (emb c) cap (anchor c) (fun _ => True)) := by
    letI : Fintype c := Fintype.ofFinite c
    let D := (Finset.univ.image (fun x : c =>
      twoRootDistance c.toSimpleGraph (anchor c) (anchor c) x)).sup id
    have rad (x : c) : twoRootDistance c.toSimpleGraph (anchor c) (anchor c) x ≤ D := by
      apply Finset.le_sup (f := id)
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    exact RootedScopedBags.solveScopes (emb := emb c) (H := c.toSimpleGraph)
      (d.physical_block_leaf_solver simple full D r hr mark off tight hnest)
      (anchor c) (anchor c) (anchor c) (component_incidence simple c) c.connected_toSimpleGraph rad
  let B (c : H.ConnectedComponent) := Classical.choice (has c)
  letI (c : H.ConnectedComponent) : PartialOrder (B c).Node := (B c).order
  let J := Σ c : H.ConnectedComponent, (B c).Node
  let bag (j : J) : Finset G.Vertex := (B j.1).bagData.bag j.2
  have loc (j : J) (v : G.Vertex) (hv : v ∈ bag j) : H.connectedComponentMk v = j.1 := by
    obtain ⟨u,hu⟩ := (B j.1).scope j.2 v hv
    have eq : u.val = v := hu
    exact eq ▸ u.property
  refine ⟨J,inferInstance,⟨{
    depth := fun j => (B j.1).bagData.depth j.2
    depth_strict := ?_
    ancestors := ?_
    bags := bag
    capacity := fun j => (B j.1).bagData.size j.2
    vertex_support := ?_
    edge_support := ?_ }⟩⟩
  · rintro _ _ ⟨c,x,y,h⟩
    exact (B c).bagData.depth_strict h
  · rintro _ ⟨u,y⟩ _ ⟨c,x,z,hxz⟩ hyz
    have eq : u = c := (Sigma.le_def.mp hyz).choose
    subst u
    have hy := Sigma.mk_le_mk_iff.mp hyz
    exact ((B c).bagData.ancestors hxz hy).imp (Sigma.LE.fiber _ _ _) (Sigma.LE.fiber _ _ _)
  · intro v
    let c := H.connectedComponentMk v
    obtain ⟨j,hj⟩ := (B c).vertex ⟨v,rfl⟩
    obtain ⟨o,ho,least,conv⟩ := (B c).bagData.trace v ⟨j,hj⟩
    refine ⟨⟨c,o⟩,ho,?_,?_⟩
    · rintro ⟨i,k⟩ hk
      have eq : c = i := loc ⟨i,k⟩ v hk
      subst i
      exact Sigma.LE.fiber _ _ _ (least _ hk)
    · rintro ⟨i,k⟩ hk ⟨l,m⟩ hl hm
      cases hl with
      | fiber _ _ _ hlow =>
        cases hm with
        | fiber _ _ _ hhigh => exact conv _ hk _ hlow hhigh
  · intro e
    let c := H.connectedComponentMk (G.src e)
    have adj : H.Adj (G.src e) (G.dst e) := ⟨e,Or.inl ⟨rfl,rfl⟩,simple.1 e⟩
    have both : e ∈ scopeEdges G (range (emb c)) :=
      ⟨⟨⟨_,rfl⟩,rfl⟩,⟨⟨_,c.mem_supp_of_adj_mem_supp rfl adj⟩,rfl⟩⟩
    obtain ⟨j,hj,hk⟩ := (B c).bagData.edge_support e both
    exact ⟨⟨c,j⟩,hj,hk⟩

end Q23.Repair
#print axioms Q23.Repair.physical_block_reduction
