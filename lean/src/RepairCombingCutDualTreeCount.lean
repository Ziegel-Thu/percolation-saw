import RepairCombingCutDualRotation
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Set SimpleGraph
namespace Q23.Repair

variable {F : Type*} {G : FiniteMultigraph}

/-- The support of the dual only forgets parallel occurrences. Any
simple dual edge still comes from an exact original edge occurrence. -/
theorem dual_edge_occurrence (left right : G.Edge → F) (S : Set G.Edge)
    (d : (dualSelectedGraph left right S).edgeSet) :
    ∃ e : S, s(left e.val, right e.val) = d.val := by
  obtain ⟨q,hq⟩ := d
  induction q using Sym2.ind with
  | h x y =>
    obtain ⟨_,e,he,eh⟩ := (SimpleGraph.mem_edgeSet _).mp hq
    rcases eh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨⟨e,he⟩,rfl⟩
    · exact ⟨⟨e,he⟩,Sym2.eq_swap⟩

theorem dual_edgeSet_card_le (left right : G.Edge → F) (S : Set G.Edge) :
    Nat.card (dualSelectedGraph left right S).edgeSet ≤ Nat.card S := by
  haveI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  let f (d : (dualSelectedGraph left right S).edgeSet) : S :=
    (dual_edge_occurrence left right S d).choose
  apply Nat.card_le_card_of_injective f
  intro a b eq
  apply Subtype.ext
  exact (dual_edge_occurrence left right S a).choose_spec.symm.trans
    ((congrArg (fun e : S => s(left e.val,right e.val)) eq).trans
      (dual_edge_occurrence left right S b).choose_spec)

/-- Complementary dual connectivity plus the numerical Euler budget
suffices for a true dual tree. No extra assumption that the dual itself
is initially simple, or that every original edge gives distinct dual
ends, is needed; its simple support automatically has maximal count. -/
theorem dual_complement_isTree_of_euler [Finite F] [Nonempty F]
    (left right : G.Edge → F) (T : Set G.Edge)
    (full : ∀ f g, (dualSelectedGraph left right univ).Reachable f g)
    (rot : ∀ v : G.Vertex, IsEmpty (PrimalIncidentDart G v) ∨
      Nonempty (DualFaceRotation left right v))
    (tree_bridge : ∀ e ∈ T, ∀ P : GraphPath G, P.start = G.src e → P.finish = G.dst e →
      ¬ P.edgeSet ⊆ T \ {e})
    (heuler : Nat.card (Tᶜ : Set G.Edge) + 1 ≤ Nat.card F) :
    (dualSelectedGraph left right Tᶜ).IsTree := by
  have hconn : (dualSelectedGraph left right Tᶜ).Connected := (SimpleGraph.connected_iff _).2
    ⟨dual_complement_reachable_of_rotation left right T full rot tree_bridge,inferInstance⟩
  have hlow := hconn.card_vert_le_card_edgeSet_add_one
  have hupp := dual_edgeSet_card_le left right Tᶜ
  exact SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn,by omega⟩

end Q23.Repair
#print axioms Q23.Repair.dual_complement_isTree_of_euler
