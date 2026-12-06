import RepairCombingCutScopeAssembly

open Set SimpleGraph
namespace Q23.Repair
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))

namespace RootedScopedBags
variable {G K : FiniteMultigraph} {U : Type} {k : ℕ} {J : Type} [PartialOrder J]

/-- Relabel each local finite bag back into the original graph, with
exact preservation of its cardinality and occurrence set. -/
def ofLocalBags (emb : U ↪ G.Vertex) (labels : K.Vertex ≃ U) (touch : U)
    (A : PlacedBandBags K univ k J)
    (cover : ∀ e ∈ scopeEdges G (range emb), ∃ f : K.Edge,
      (emb (labels (K.src f)) = G.src e ∧ emb (labels (K.dst f)) = G.dst e) ∨
      (emb (labels (K.dst f)) = G.src e ∧ emb (labels (K.src f)) = G.dst e))
    (verts : ∀ v, {j | v ∈ A.bag j}.Nonempty)
    (rooted : labels.symm touch ∈ A.bag A.root.root)
    (qualifies : Finset G.Vertex → Prop)
    (ok : ∀ j, qualifies ((A.bag j).map (labels.toEmbedding.trans emb))) :
    RootedScopedBags G U emb k touch qualifies := by
  let m := labels.toEmbedding.trans emb
  let T : PlacedBandBags G (scopeEdges G (range emb)) k J := {
    root := A.root
    offset := A.offset
    depth := A.depth
    depth_strict := A.depth_strict
    depth_lt := A.depth_lt
    ancestors := A.ancestors
    bag := fun j => (A.bag j).map m
    size := by intro j; rw [Finset.card_map]; exact A.size j
    trace := by
      intro v hv
      obtain ⟨j,hj⟩ := hv
      obtain ⟨x,hx,hxv⟩ := Finset.mem_map.mp hj
      subst v
      have eq : {j | m x ∈ (A.bag j).map m} = {j | x ∈ A.bag j} := by
        ext j
        exact Finset.mem_map' m
      rw [eq]
      exact A.trace x ⟨j,hx⟩
    edge_support := by
      intro e he
      obtain ⟨f,hf⟩ := cover e he
      obtain ⟨j,hs,ht⟩ := A.edge_support f (mem_univ _)
      rcases hf with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact ⟨j,Finset.mem_map.mpr ⟨_,hs,h1⟩,Finset.mem_map.mpr ⟨_,ht,h2⟩⟩
      · exact ⟨j,Finset.mem_map.mpr ⟨_,ht,h1⟩,Finset.mem_map.mpr ⟨_,hs,h2⟩⟩ }
  refine ⟨J,inferInstance,T,?_,?_,?_,ok⟩
  · intro j v hv
    obtain ⟨x,_,h⟩ := Finset.mem_map.mp hv
    exact ⟨labels x,h⟩
  · intro u
    obtain ⟨j,hj⟩ := verts (labels.symm u)
    exact ⟨j,Finset.mem_map.mpr ⟨_,hj,by simp [m]⟩⟩
  · exact Finset.mem_map.mpr ⟨_,rooted,by simp [m]⟩

/-- A single small scope supplies a genuine bag with its entire vertex
set, including the required anchor and every retained edge. -/
noncomputable def smallScope [Finite U] (emb : U ↪ G.Vertex) (touch : U)
    (small : Nat.card U ≤ k) (qualifies : Finset G.Vertex → Prop)
    (ok : ∀ (s : Finset G.Vertex), s.card ≤ k → qualifies s) :
    RootedScopedBags G U emb k touch qualifies := by
  classical
  letI : Fintype U := Fintype.ofFinite U
  let W := Finset.univ.map emb
  have cap : W.card ≤ k := by
    rw [Finset.card_map,Finset.card_univ,← Nat.card_eq_fintype_card]
    exact small
  have memW (v : G.Vertex) : v ∈ W ↔ v ∈ range emb := by
    simp only [W,Finset.mem_map,Finset.mem_univ,true_and,mem_range]
  let T : PlacedBandBags G (scopeEdges G (range emb)) k (Fin 1) :=
    ⟨⟨0,fun _ => Fin.zero_le _⟩,1,Fin.val,(fun _ _ h => h),(fun j => j.isLt),
      (fun _ _ _ _ _ => le_total _ _),fun _ => W,fun _ => cap,?_,?_⟩
  · refine ⟨Fin 1,inferInstance,T,?_,?_,?_,fun _ => ok _ cap⟩
    · exact fun _ v hv => (memW v).mp hv
    · exact fun u => ⟨0,(memW _).mpr (mem_range_self u)⟩
    · exact (memW _).mpr (mem_range_self touch)
  · intro v hv
    obtain ⟨j,hj⟩ := hv
    exact ⟨0,hj,fun x _ => Fin.zero_le x,fun _ _ _ _ _ => hj⟩
  · intro e he
    exact ⟨0,(memW _).mpr he.1,(memW _).mpr he.2⟩

end RootedScopedBags
end Q23.Repair
#print axioms Q23.Repair.RootedScopedBags.ofLocalBags
#print axioms Q23.Repair.RootedScopedBags.smallScope
