import RepairCombingCutScopeProject
import Mathlib.Order.WithBot

open Set
namespace Q23.Repair
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex := inferInstanceAs (DecidableEq (Fin G.vertexCount))

/-- A finite graph needs only its vertex occurrence roots and a witness
for each edge. Keep those nodes in the inherited order, and put a new
empty root above them, without changing capacity. -/
theorem finite_placed_of_annular {G : FiniteMultigraph} {n : ℕ}
    {J : Type} [PartialOrder J] (A : AnnularSectionBags G n J) :
    ∃ (K : Type) (o : PartialOrder K) (P : @PlacedBandBags G univ n K o),
      ∀ v, {j | v ∈ P.bag j}.Nonempty := by
  classical
  have vr (v) := A.vertex_support v
  choose r hr hm hi using vr
  choose s s₁ s₂ using A.edge_support
  let nodes : Set J := range r ∪ range s
  have finite : nodes.Finite := (finite_range _).union (finite_range _)
  let K := WithBot nodes
  let depth : K → ℕ := WithBot.recBotCoe 0 (fun j => A.depth j.val+1)
  let bag : K → Finset G.Vertex := WithBot.recBotCoe ∅ (fun j => A.bags j.val)
  letI : Finite nodes := finite.to_subtype
  have hd : (range (fun j : nodes => A.depth j.val+1)).Finite := finite_range _
  obtain ⟨B,hB⟩ := hd.bddAbove
  have dstrict : StrictMono depth := by
    intro x y h
    induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe
    · exact (lt_irrefl _ h).elim
    · exact Nat.zero_lt_succ _
    · exact (not_lt_of_ge bot_le h).elim
    · rename_i x y
      have hl : x < y := WithBot.coe_lt_coe.mp h
      exact Nat.succ_lt_succ (A.depth_strict (show x.val < y.val from hl))
  have anc : AncestorsComparable K := by
    intro x y z hx hy
    induction x using WithBot.recBotCoe
    · exact Or.inl bot_le
    induction y using WithBot.recBotCoe
    · exact Or.inr bot_le
    induction z using WithBot.recBotCoe
    · exact (WithBot.not_coe_le_bot _ hx).elim
    · rename_i x y z
      have h₁ : x ≤ z := WithBot.coe_le_coe.mp hx
      have h₂ : y ≤ z := WithBot.coe_le_coe.mp hy
      rcases A.ancestors (show x.val ≤ z.val from h₁) (show y.val ≤ z.val from h₂) with h|h
      · exact Or.inl (WithBot.coe_le_coe.mpr h)
      · exact Or.inr (WithBot.coe_le_coe.mpr h)
  let witness (v : G.Vertex) : nodes := ⟨r v,Or.inl (mem_range_self v)⟩
  let EW (e : G.Edge) : nodes := ⟨s e,Or.inr (mem_range_self e)⟩
  have rootMem (v : G.Vertex) : v ∈ bag (witness v) := hr v
  refine ⟨K,inferInstance,⟨⟨⊥,fun _ => bot_le⟩,B+1,depth,dstrict,?_,anc,bag,?_,?_,?_⟩,?_⟩
  · intro j
    induction j using WithBot.recBotCoe
    · exact Nat.zero_lt_succ _
    · exact Nat.lt_succ_of_le (hB (mem_range_self _))
  · intro j
    induction j using WithBot.recBotCoe
    · simp [bag]
    · exact A.capacity _
  · intro v _
    refine ⟨↑(witness v),rootMem v,?_,?_⟩
    · intro j hj
      induction j using WithBot.recBotCoe
      · exact (Finset.notMem_empty _ hj).elim
      · exact WithBot.coe_le_coe.mpr (hm v _ hj)
    · intro j hj t h₁ h₂
      induction j using WithBot.recBotCoe
      · exact (Finset.notMem_empty _ hj).elim
      induction t using WithBot.recBotCoe
      · exact (WithBot.not_coe_le_bot _ h₁).elim
      · rename_i j t
        have q₁ : witness v ≤ t := WithBot.coe_le_coe.mp h₁
        have q₂ : t ≤ j := WithBot.coe_le_coe.mp h₂
        exact hi v _ hj _ q₁ q₂
  · intro e _
    exact ⟨↑(EW e),s₁ e,s₂ e⟩
  · intro v
    exact ⟨↑(witness v),rootMem v⟩

/-- One unit of known slack accommodates an arbitrary articulation
anchor without needing to reroot the underlying bag tree. -/
theorem finite_anchored_placed_of_slack {G : FiniteMultigraph} {n : ℕ}
    {J : Type} [PartialOrder J] (A : AnnularSectionBags G n J) (touch : G.Vertex) :
    ∃ (K : Type) (o : PartialOrder K) (P : @PlacedBandBags G univ (n+1) K o),
      (∀ v, {j | v ∈ P.bag j}.Nonempty) ∧ touch ∈ P.bag P.root.root := by
  classical
  obtain ⟨K,o,P,cover⟩ := finite_placed_of_annular A
  letI := o
  let B := P.addCommon {touch} (n+1) (fun j =>
    (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add_right (P.size j) 1))
  refine ⟨K,o,B,?_ ,Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  intro v
  obtain ⟨j,hj⟩ := cover v
  exact ⟨j,Finset.mem_union_left _ hj⟩

end Q23.Repair
#print axioms Q23.Repair.finite_placed_of_annular
#print axioms Q23.Repair.finite_anchored_placed_of_slack
