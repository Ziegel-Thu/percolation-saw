import RepairAnnularOrderShift

namespace Q23.Repair.AnnularSlit

/-- If two observed trial pairings commute, and the second is the first
followed by an inverse successor, the first commutes with the successor
itself. This is the algebra behind using a one-step trial. -/
theorem commute_successor_of_two_trials {ι : Type*} (π next : ι ≃ ι)
    (h : ∀ i, π ((π.trans next.symm) i) = (π.trans next.symm) (π i)) :
    ∀ j, π (next j) = next (π j) := by
  intro j
  have hj := h (π.symm (next j))
  change π (next.symm (π (π.symm (next j)))) =
    next.symm (π (π (π.symm (next j)))) at hj
  rw [π.apply_symm_apply,next.symm_apply_apply] at hj
  exact (next.symm_apply_eq.mp hj.symm)

def sortedSuccessor {ι : Type*} {m : ℕ} (k : Fin (m+1) ≃ ι) : ι ≃ ι :=
  k.symm.trans ((Equiv.addRight (1 : Fin (m+1))).trans k)

theorem sortedSuccessor_apply {ι : Type*} {m : ℕ} (k : Fin (m+1) ≃ ι) (i : Fin (m+1)) :
    sortedSuccessor k (k i) = k (i+1) := by
  change k (k.symm (k i) + 1) = _
  rw [k.symm_apply_apply]

theorem commutes_sortedSuccessor_translation {ι : Type*} {m : ℕ} (k : Fin (m+1) ≃ ι)
    (π : ι ≃ ι) (h : ∀ j, π (sortedSuccessor k j) = sortedSuccessor k (π j)) :
    ∃ δ : Fin (m+1), ∀ i, π (k i) = k (i+δ) := by
  let p (i : Fin (m+1)) := k.symm (π (k i))
  have hnext (i) : p (i+1) = p i+1 := by
    have hh := congrArg k.symm (h (k i))
    rw [sortedSuccessor_apply] at hh
    change p (i+1) = k.symm (k (p i+1)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  refine ⟨p 0,fun i => ?_⟩
  have hr := fin_commutes_successor_is_rotation p hnext i
  have he := congrArg k hr
  change k (k.symm (π (k i))) = k (p 0+i) at he
  rw [k.apply_symm_apply, add_comm (p 0) i] at he
  exact he

end Q23.Repair.AnnularSlit
#print axioms Q23.Repair.AnnularSlit.commutes_sortedSuccessor_translation
