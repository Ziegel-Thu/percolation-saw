import RepairCombingCutTwoRootChains

open Set Function SimpleGraph
namespace Q23.Repair

variable {V : Type*} {H : SimpleGraph V} (hc : H.Connected) (a b u : V)

/-- Primal descendants in the single selected two-cap forest. -/
def twoRootDescendants : Set V := {v | u ∈ twoRootChain hc a b v}

theorem twoRootDescendants_to_ancestor (x : twoRootDescendants hc a b u) :
    (H.induce (twoRootDescendants hc a b u)).Reachable x
      ⟨u,twoRootChain_self hc a b u⟩ := by
  let p := twoRootParent hc a b
  let δ := twoRootDistance H a b
  have aux (n : ℕ) (x : twoRootDescendants hc a b u) (hn : n ≤ δ x.val)
      (he : p^[n] x.val = u) :
      (H.induce (twoRootDescendants hc a b u)).Reachable x
        ⟨u,twoRootChain_self hc a b u⟩ := by
    induction n generalizing x with
    | zero =>
      have hsub : x = ⟨u,twoRootChain_self hc a b u⟩ := Subtype.ext he
      rw [hsub]
    | succ n ih =>
      rcases twoRootParent_spec hc a b x.val with ⟨hz,hp⟩ | ⟨hadj,hδ⟩
      · have hz' : δ x.val = 0 := hz
        omega
      · have hd' : δ (p x.val) + 1 = δ x.val := hδ
        have hn' : n ≤ δ (p x.val) := by omega
        have he' : p^[n] (p x.val) = u := he
        let y : twoRootDescendants hc a b u :=
          ⟨p x.val,(twoRootChain_mem_iff hc a b).2 ⟨n,hn',he'⟩⟩
        have hh : (H.induce (twoRootDescendants hc a b u)).Adj x y := hadj
        exact hh.reachable.trans (ih y hn' he')
  obtain ⟨n,hn,he⟩ := (twoRootChain_mem_iff hc a b).1 x.property
  exact aux n x hn he

theorem twoRootDescendants_reachable (x y : twoRootDescendants hc a b u) :
    (H.induce (twoRootDescendants hc a b u)).Reachable x y :=
  (twoRootDescendants_to_ancestor hc a b u x).trans
    (twoRootDescendants_to_ancestor hc a b u y).symm

end Q23.Repair
#print axioms Q23.Repair.twoRootDescendants_reachable
