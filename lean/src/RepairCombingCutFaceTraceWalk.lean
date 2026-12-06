import RepairCombingCutFaceTraceSeparator
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

open Set
namespace Q23.Repair

/-- A connected set of actual primal descendants meeting both closed
sides must meet the separator. A path in the whole graph does not
suffice; the connectivity here is on the induced descendant subgraph. -/
theorem induced_reachable_meets_separator {V : Type*} (G : SimpleGraph V)
    (D I O S : Set V) (side : V → Bool)
    (hin : ∀ ⦃v⦄, v ∈ I → v ∉ S → side v = true)
    (hout : ∀ ⦃v⦄, v ∈ O → v ∉ S → side v = false)
    (hedge : ∀ ⦃x y⦄, G.Adj x y → x ∉ S → y ∉ S → side x = side y)
    {x y : D} (hx : x.val ∈ I) (hy : y.val ∈ O)
    (R : (G.induce D).Reachable x y) :
    ∃ v ∈ S, v ∈ D := by
  classical
  by_contra h
  have no (z : D) : z.val ∉ S := fun hs => h ⟨z.val,hs,z.property⟩
  obtain ⟨w⟩ := R
  have eq : ∀ {a b : D}, (G.induce D).Walk a b → side a.val = side b.val := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons u v w e p ih => exact (hedge e (no u) (no v)).trans ih
  have hbad : true = false := (hin hx (no x)).symm.trans ((eq w).trans (hout hy (no y)))
  cases hbad

end Q23.Repair
#print axioms Q23.Repair.induced_reachable_meets_separator
