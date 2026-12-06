import RepairHarrisTrifurcationBoundarySpec
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

open Set SimpleGraph
namespace Q23.RepairPercolation.Harris

def MarkedConnectedSeparatorBound : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ B : Finset V, (markedThreeSeparators G B).card ≤ B.card

/-- The original cardinality bound follows by counting only within each
actual connected component and combining the componentwise injections. -/
theorem marked_three_separator_bound_of_connected (solve : MarkedConnectedSeparatorBound) :
    MarkedThreeSeparatorBound := by
  classical
  intro V _ G B
  let S := markedThreeSeparators G B
  let Bc (c : G.ConnectedComponent) : Finset c := Finset.univ.filter (fun x => x.val ∈ B)
  let Sc (c : G.ConnectedComponent) : Finset c := Finset.univ.filter (fun x => x.val ∈ S)
  have count (c : G.ConnectedComponent) : (Sc c).card ≤ (Bc c).card := by
    have sub : Sc c ⊆ markedThreeSeparators c.toSimpleGraph (Bc c) := by
      intro x hx
      have hs : x.val ∈ S := (Finset.mem_filter.mp hx).2
      obtain ⟨hnot,a,ha,hdis⟩ := (Finset.mem_filter.mp hs).2
      have ain (i : Fin 3) : a i ∈ c :=
        (c.mem_supp_iff (a i)).mpr ((ConnectedComponent.sound
          ((G.reachable_iff_reflTransGen x.val (a i)).mpr (ha i).2)).symm.trans x.property)
      let b (i : Fin 3) : c := ⟨a i,ain i⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,b,?_,?_⟩
      · intro h
        exact hnot (Finset.mem_filter.mp h).2
      · intro i
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ha i).1⟩,
          (c.toSimpleGraph.reachable_iff_reflTransGen _ _).mp
            (c.reachable_toSimpleGraph x.property (ain i))⟩
      · intro i j hij h
        apply hdis i j hij
        exact Relation.ReflTransGen.lift Subtype.val
          (fun _ _ step => ⟨step.1,fun he => step.2.1 (Subtype.ext he),
            fun he => step.2.2 (Subtype.ext he)⟩) _ _ h
    exact (Finset.card_le_card sub).trans (solve c.toSimpleGraph c.connected_toSimpleGraph (Bc c))
  have emb (c : G.ConnectedComponent) : Nonempty (Sc c ↪ Bc c) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_coe] using count c
  let g (c : G.ConnectedComponent) := Classical.choice (emb c)
  let index (x : S) := G.connectedComponentMk x.val
  let nest (x : S) : Sc (index x) :=
    ⟨⟨x.val,rfl⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩
  let map (x : S) : B :=
    ⟨(g (index x) (nest x)).val.val,(Finset.mem_filter.mp (g (index x) (nest x)).property).2⟩
  have idxMap (x : S) : G.connectedComponentMk (map x).val = index x :=
    (g (index x) (nest x)).val.property
  apply Finset.card_le_card_of_injective (f := map)
  intro x y he
  have hi : index x = index y := (idxMap x).symm.trans
    ((congrArg (fun z : B => G.connectedComponentMk z.val) he).trans (idxMap y))
  have fiber {c : G.ConnectedComponent} (u w : Sc c)
      (h : (g c u).val.val = (g c w).val.val) : u.val.val = w.val.val := by
    exact congrArg (fun z : Sc c => z.val.val) ((g c).injective (Subtype.ext (Subtype.ext h)))
  have carry {c d : G.ConnectedComponent} (h : c = d) (t : Sc d) :
      ((h.symm ▸ t : Sc c)).val.val = t.val.val := by subst d; rfl
  have carryg {c d : G.ConnectedComponent} (h : c = d) (t : Sc d) :
      (g c (h.symm ▸ t)).val.val = (g d t).val.val := by subst d; rfl
  have he' : (g (index x) (nest x)).val.val = (g (index y) (nest y)).val.val :=
    congrArg (fun z : B => z.val) he
  apply Subtype.ext
  exact (fiber (nest x) (hi.symm ▸ nest y) (he'.trans (carryg hi (nest y)).symm)).trans
    (carry hi (nest y))

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.marked_three_separator_bound_of_connected
