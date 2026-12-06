import RepairCombingCutRecursiveScopes
import RepairCombingCutGlueAt

open Set SimpleGraph
namespace Q23.Repair

def scopeEdges (G : FiniteMultigraph) (S : Set G.Vertex) : Set G.Edge :=
  {e | G.src e ∈ S ∧ G.dst e ∈ S}

structure RootedScopedBags (G : FiniteMultigraph) (U : Type)
    (emb : U ↪ G.Vertex) (k : ℕ) (touch : U)
    (qualifies : Finset G.Vertex → Prop) where
  Node : Type
  order : PartialOrder Node
  bagData : @PlacedBandBags G (scopeEdges G (range emb)) k Node order
  scope : ∀ j v, v ∈ bagData.bag j → v ∈ range emb
  vertex : ∀ u, ∃ j, emb u ∈ bagData.bag j
  anchor : emb touch ∈ bagData.bag bagData.root.root
  qualified : ∀ j, qualifies (bagData.bag j)

namespace ActualCutSplit
variable {U : Type} {H : SimpleGraph U} {c : U}

theorem gate_mem_left (S : ActualCutSplit H c) : c ∈ S.left.side :=
  Eq.mp (congrArg (fun x => x ∈ S.left.side) S.left_gate) S.left.has_gate

theorem gate_mem_right (S : ActualCutSplit H c) : c ∈ S.right.side :=
  Eq.mp (congrArg (fun x => x ∈ S.right.side) S.right_gate) S.right.has_gate

def swap (S : ActualCutSplit H c) : ActualCutSplit H c :=
  ⟨S.right,S.left,S.right_gate,S.left_gate,(union_comm _ _).trans S.covers,
    (inter_comm _ _).trans S.meets,S.right_strict,S.left_strict⟩

end ActualCutSplit

namespace RootedScopedBags
variable {G : FiniteMultigraph} {U : Type} {H : SimpleGraph U} {c : U}
variable (emb : U ↪ G.Vertex)
variable (S : ActualCutSplit H c)

def scopedEmbedding (A : Set U) : A ↪ G.Vertex := (Function.Embedding.subtype _).trans emb

theorem edge_scope_union (covered : ∀ ⦃x y⦄, (∃ e, G.Incident e (emb x) (emb y)) → H.Adj x y) :
    scopeEdges G (range (scopedEmbedding emb S.left.side)) ∪
        scopeEdges G (range (scopedEmbedding emb S.right.side)) =
      scopeEdges G (range emb) := by
  ext e
  constructor
  · rintro (⟨⟨u,hu⟩,⟨v,hv⟩⟩|⟨⟨u,hu⟩,⟨v,hv⟩⟩) <;>
      exact ⟨⟨u.val,hu⟩,⟨v.val,hv⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have h : H.Adj u v := covered ⟨e,Or.inl ⟨hu.symm,hv.symm⟩⟩
    rcases S.cover_edge h with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact Or.inl ⟨⟨⟨u,hl⟩,hu⟩,⟨⟨v,hr⟩,hv⟩⟩
    · exact Or.inr ⟨⟨⟨u,hl⟩,hu⟩,⟨⟨v,hr⟩,hv⟩⟩

theorem only_gate_shared {x : G.Vertex}
    (l : x ∈ range (scopedEmbedding emb S.left.side))
    (r : x ∈ range (scopedEmbedding emb S.right.side)) :
    x = emb c := by
  obtain ⟨u,hu⟩ := l
  obtain ⟨v,hv⟩ := r
  have eq : u.val = v.val := emb.injective (hu.trans hv.symm)
  exact hu.symm.trans (congrArg emb (S.shared_vertex u.property (Eq.mp (congrArg (fun j => j ∈ S.right.side) eq.symm) v.property)))

def rescope {E E' : Set G.Edge} {k : ℕ} {J : Type} [PartialOrder J]
    (A : PlacedBandBags G E k J) (h : E' ⊆ E) : PlacedBandBags G E' k J :=
  { A with edge_support := fun e he => A.edge_support e (h he) }

/-- Gluing scope bags does not charge any extra width. The parent root
anchor is inherited from the side containing it, and the other side
only needs to be rooted at its unique physical articulation. -/
noncomputable def joinScopes {k : ℕ} {touch : U} (hl : touch ∈ S.left.side)
    (qualifies : Finset G.Vertex → Prop)
    (covered : ∀ ⦃x y⦄, (∃ e, G.Incident e (emb x) (emb y)) → H.Adj x y)
    (A : RootedScopedBags G S.left.side (scopedEmbedding emb S.left.side) k ⟨touch,hl⟩ qualifies)
    (B : RootedScopedBags G S.right.side (scopedEmbedding emb S.right.side) k
      ⟨c,S.gate_mem_right⟩ qualifies) :
    RootedScopedBags G U emb k touch qualifies := by
  classical
  letI := A.order
  letI := B.order
  let j₀ := Classical.choose (A.vertex ⟨c,S.gate_mem_left⟩)
  have hAt : emb c ∈ A.bagData.bag j₀ := Classical.choose_spec (A.vertex _)
  have hRoot : emb c ∈ B.bagData.bag B.bagData.root.root := B.anchor
  let R := A.bagData.joinAt B.bagData j₀ (fun v ⟨i,hi⟩ ⟨j,hj⟩ => by
    have eq := only_gate_shared emb S (A.scope i v hi) (B.scope j v hj)
    subst v
    exact ⟨hAt,hRoot⟩)
  let X := rescope R (edge_scope_union emb S covered).ge
  refine ⟨AttachedBandNode A.Node B.Node j₀,inferInstance,X,?_,?_,A.anchor,?_⟩
  · intro j v hv
    cases j with
    | left i =>
      obtain ⟨u,hu⟩ := A.scope i v hv
      exact ⟨u.val,hu⟩
    | right i =>
      obtain ⟨u,hu⟩ := B.scope i v hv
      exact ⟨u.val,hu⟩
  · intro u
    rcases S.cover_vertex u with ul|ur
    · obtain ⟨i,hi⟩ := A.vertex ⟨u,ul⟩
      exact ⟨.left i,hi⟩
    · obtain ⟨i,hi⟩ := B.vertex ⟨u,ur⟩
      exact ⟨.right i,hi⟩
  · intro j
    cases j with
    | left i => exact A.qualified i
    | right i => exact B.qualified i

/-- The exact leaf obligation. Every verified local solver may use
the full geometry at its induced scope; the remaining global proof
below has no separate block-gluing hypothesis. -/
def LeafSolver (G : FiniteMultigraph) (k D : ℕ)
    (qualifies : Finset G.Vertex → Prop) : Prop :=
  ∀ (U : Type) [Finite U] (emb : U ↪ G.Vertex) (H : SimpleGraph U) (a b touch : U),
    (∀ x y, H.Adj x y ↔ ∃ e, G.Incident e (emb x) (emb y)) →
    H.Connected → (∀ x, twoRootDistance H a b x ≤ D) →
    (∀ c, (H.induce ({c}ᶜ : Set U)).Preconnected) →
    Nonempty (RootedScopedBags G U emb k touch qualifies)

private theorem solveScopesAux {G : FiniteMultigraph} {k D : ℕ}
    {qualifies : Finset G.Vertex → Prop} (solve : LeafSolver G k D qualifies) (n : ℕ) :
    ∀ (U : Type) [Finite U] (emb : U ↪ G.Vertex) (H : SimpleGraph U) (a b touch : U),
      Nat.card U = n →
      (∀ x y, H.Adj x y ↔ ∃ e, G.Incident e (emb x) (emb y)) →
      H.Connected → (∀ x, twoRootDistance H a b x ≤ D) →
      Nonempty (RootedScopedBags G U emb k touch qualifies) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ emb H a b touch card edges conn radius
    classical
    by_cases good : ∀ c : U, (H.induce ({c}ᶜ : Set U)).Preconnected
    · exact solve U emb H a b touch edges conn radius good
    · obtain ⟨c,hc⟩ := not_forall.mp good
      obtain ⟨S0⟩ := actual_cut_split_of_deleted_not_preconnected c hc
      have opt : ∃ S : ActualCutSplit H c, touch ∈ S.left.side := by
        rcases S0.cover_vertex touch with h|h
        · exact ⟨S0,h⟩
        · exact ⟨S0.swap,h⟩
      obtain ⟨S,hl⟩ := opt
      have hL : Nat.card S.left.side < n := S.smaller.1.trans_eq card
      have hR : Nat.card S.right.side < n := S.smaller.2.trans_eq card
      have rel (A : Set U) (x y : A) :
          (H.induce A).Adj x y ↔ ∃ e, G.Incident e (scopedEmbedding emb A x) (scopedEmbedding emb A y) :=
        edges x.val y.val
      obtain ⟨L⟩ := ih _ hL _ (scopedEmbedding emb S.left.side) (H.induce S.left.side)
        (S.left.project a) (S.left.project b) ⟨touch,hl⟩ rfl (rel _)
        (S.left.induced_connected conn) (S.left.induced_radius conn a b D radius)
      obtain ⟨R⟩ := ih _ hR _ (scopedEmbedding emb S.right.side) (H.induce S.right.side)
        (S.right.project a) (S.right.project b) ⟨c,S.gate_mem_right⟩ rfl (rel _)
        (S.right.induced_connected conn) (S.right.induced_radius conn a b D radius)
      exact ⟨joinScopes emb S hl qualifies (fun {_ _} h => (edges _ _).mpr h) L R⟩

theorem solveScopes {k D : ℕ} {qualifies : Finset G.Vertex → Prop}
    (solve : LeafSolver G k D qualifies)
    [Finite U] (a b touch : U)
    (edges : ∀ x y, H.Adj x y ↔ ∃ e, G.Incident e (emb x) (emb y))
    (conn : H.Connected) (radius : ∀ x, twoRootDistance H a b x ≤ D) :
    Nonempty (RootedScopedBags G U emb k touch qualifies) :=
  solveScopesAux solve (Nat.card U) U emb H a b touch rfl edges conn radius

end RootedScopedBags
end Q23.Repair
#print axioms Q23.Repair.RootedScopedBags.joinScopes

#print axioms Q23.Repair.RootedScopedBags.solveScopes
