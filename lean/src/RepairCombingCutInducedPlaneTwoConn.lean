import RepairCombingCutInducedArcScopes
import RepairCombingCutRecursiveScopes

open Set SimpleGraph
open scoped Graph
namespace Q23.Repair.ArcGraphSystem
variable {V B : Type*} (S : ArcGraphSystem V B)

theorem support_adj_link {x y : V} (h : S.support.Adj x y) :
    ∃ e, S.graph.IsLink e (S.point x) (S.point y) := by
  obtain ⟨_,e,h|h⟩ := h
  · exact ⟨e,Or.inl ⟨congrArg S.point h.1.symm,congrArg S.point h.2.symm⟩⟩
  · exact ⟨e,Or.inr ⟨congrArg S.point h.2.symm,congrArg S.point h.1.symm⟩⟩

theorem reaches_of_support_walk {x y : V} (p : S.support.Walk x y) :
    S.graph.Reaches (S.point x) (S.point y) := by
  induction p with
  | nil => exact Graph.Reaches.refl (mem_range_self _)
  | cons h p ih =>
    obtain ⟨e,he⟩ := S.support_adj_link h
    exact (Graph.Reaches.of_isLink he).trans ih

theorem reaches_of_deleted_support_walk (c : V)
    {x y : ({c}ᶜ : Set V)} (p : (S.support.induce ({c}ᶜ : Set V)).Walk x y) :
    (S.graph.deleteVerts {S.point c}).Reaches (S.point x.val) (S.point y.val) := by
  induction p with
  | @nil x =>
    exact Graph.Reaches.refl (Graph.mem_deleteVerts_singleton_of_ne
      (mem_range_self x.val) (fun h => x.property (S.injective h)))
  | @cons x z y h p ih =>
    obtain ⟨e,he⟩ := S.support_adj_link (show S.support.Adj x.val z.val from h)
    have hdel : (S.graph.deleteVerts {S.point c}).IsLink e (S.point x.val) (S.point z.val) :=
      (Graph.deleteVerts_isLink _ _).mpr ⟨he,
        (fun h => x.property (S.injective h)),(fun h => z.property (S.injective h))⟩
    exact (Graph.Reaches.of_isLink hdel).trans ih

/-- Feed a large real leaf of the induced cut plan into the existing
topological triangulation machinery: two-connectivity of its drawn
graph is the deletion property of its exact simple support. -/
theorem twoConnected_of_leaf [Finite V] (three : 3 ≤ Nat.card V)
    (conn : S.support.Connected)
    (noCut : ∀ c : V, (S.support.induce ({c}ᶜ : Set V)).Preconnected) :
    S.graph.IsTwoConnected := by
  have hV : V(S.graph).Finite := Set.finite_range _
  have h3 : S.graph.HasThreeVertices := by
    apply (Graph.hasThreeVertices_iff_ncard hV).mpr
    change 3 ≤ (range S.point).ncard
    rw [← Set.image_univ,Set.ncard_image_of_injective _ S.injective,Set.ncard_univ]
    exact three
  refine ⟨h3,?_,?_⟩
  · have non : V(S.graph).Nonempty := by
      obtain ⟨x⟩ := conn.nonempty
      exact ⟨_,mem_range_self x⟩
    refine ⟨non,?_⟩
    rintro x ⟨u,rfl⟩ y ⟨v,rfl⟩
    obtain ⟨p⟩ := conn.preconnected u v
    exact S.reaches_of_support_walk p
  · rintro z ⟨c,rfl⟩
    obtain ⟨w,hw,hne,_⟩ := h3.exists_ne_ne (S.point c) (S.point c)
    refine ⟨⟨w,Graph.mem_deleteVerts_singleton_of_ne hw hne⟩,?_⟩
    intro x hx y hy
    obtain ⟨⟨u,rfl⟩,hu⟩ := Graph.mem_deleteVerts_singleton.mp hx
    obtain ⟨⟨v,rfl⟩,hv⟩ := Graph.mem_deleteVerts_singleton.mp hy
    let u' : ({c}ᶜ : Set V) := ⟨u,fun e => hu (congrArg S.point e)⟩
    let v' : ({c}ᶜ : Set V) := ⟨v,fun e => hv (congrArg S.point e)⟩
    obtain ⟨p⟩ := noCut c u' v'
    exact S.reaches_of_deleted_support_walk c p

end Q23.Repair.ArcGraphSystem
#print axioms Q23.Repair.ArcGraphSystem.twoConnected_of_leaf
