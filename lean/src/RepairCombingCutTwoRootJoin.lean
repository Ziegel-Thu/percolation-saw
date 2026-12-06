import RepairCombingCutTwoRootConnected

open Function SimpleGraph
namespace Q23.Repair

variable {V : Type*} {H : SimpleGraph V} (hc : H.Connected) (a b : V)

noncomputable def twoRootCap (v : V) : V :=
  (twoRootParent hc a b)^[twoRootDistance H a b v] v

theorem twoRootCap_eq (v : V) : twoRootCap hc a b v = a ∨ twoRootCap hc a b v = b :=
  twoRootParent_iterate_cap hc a b v

theorem twoRootCap_parent (v : V) :
    twoRootCap hc a b (twoRootParent hc a b v) = twoRootCap hc a b v := by
  rcases twoRootParent_spec hc a b v with ⟨_,hP⟩ | ⟨_,hδ⟩
  · rw [hP]
  · simp only [twoRootCap]
    rw [← hδ,Function.iterate_succ_apply]

theorem twoRootCap_a : twoRootCap hc a b a = a := by
  have h := (twoRootDistance_zero_iff hc a b a).mpr (Or.inl rfl)
  simpa [twoRootCap,h]

theorem twoRootCap_b : twoRootCap hc a b b = b := by
  have h := (twoRootDistance_zero_iff hc a b b).mpr (Or.inr rfl)
  simpa [twoRootCap,h]

/-- A genuine single edge joins the two selected root components, even
with arbitrary choices among equal shortest parents. Its endpoint
routes have their originally selected caps, not substitute caps. -/
theorem twoRootCap_exists_join (hne : a ≠ b) :
    ∃ u v, H.Adj u v ∧ twoRootCap hc a b u = a ∧ twoRootCap hc a b v = b := by
  by_contra! h
  have hsame : ∀ ⦃u v⦄, H.Adj u v → twoRootCap hc a b u = twoRootCap hc a b v := by
    intro u v he
    rcases twoRootCap_eq hc a b u with hu | hu <;>
      rcases twoRootCap_eq hc a b v with hv | hv
    · exact hu.trans hv.symm
    · exact False.elim (h u v he hu hv)
    · exact False.elim (h v u he.symm hv hu)
    · exact hu.trans hv.symm
  obtain ⟨p⟩ := hc a b
  have hwalk : ∀ ⦃u v⦄, H.Walk u v → twoRootCap hc a b u = twoRootCap hc a b v := by
    intro u v q
    induction q with
    | nil => rfl
    | cons he t ih => exact (hsame he).trans ih
  exact hne ((twoRootCap_a hc a b).symm.trans ((hwalk p).trans (twoRootCap_b hc a b)))

end Q23.Repair
#print axioms Q23.Repair.twoRootCap_exists_join
