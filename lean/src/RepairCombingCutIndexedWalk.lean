import RepairCombingCutShortOddWalk
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

open SimpleGraph
namespace Q23.Repair

/-- Bridge between a finite sequence with original indexed incidences and
the walk parity API, with exact edges and length, not merely reachability. -/
theorem indexed_walk_parity {V : Type*} {H : SimpleGraph V} (label : V → V → ZMod 2)
    (n : ℕ) (v : Fin (n+1) → V)
    (hadj : ∀ i : Fin n, H.Adj (v i.castSucc) (v i.succ)) :
    ∃ p : H.Walk (v 0) (v (Fin.last n)),
      p.length = n ∧ frontierWalkParity label p =
        ∑ i : Fin n, label (v i.castSucc) (v i.succ) := by
  induction n with
  | zero =>
    have h : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h]
    exact ⟨.nil,rfl,by simp [frontierWalkParity]⟩
  | succ n ih =>
    let a (i : Fin (n+1)) := v i.castSucc
    have e (i : Fin n) : H.Adj (a i.castSucc) (a i.succ) := hadj i.castSucc
    obtain ⟨q,hq,hp⟩ := ih a e
    have he : H.Adj (a (Fin.last n)) (v (Fin.last (n+1))) := hadj (Fin.last n)
    let p := q.append he.toWalk
    refine ⟨p,?_,?_⟩
    · change (q.append he.toWalk).length = n+1
      rw [Walk.length_append,hq]
      rfl
    · change frontierWalkParity label (q.append he.toWalk) = _
      rw [Fin.sum_univ_castSucc,frontierWalkParity_append,hp]
      change _ + (label (a (Fin.last n)) (v (Fin.last (n+1))) + 0) = _
      rw [add_zero]
      rfl

end Q23.Repair
#print axioms Q23.Repair.indexed_walk_parity
