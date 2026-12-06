import RepairCombingCutParentOrder
import RepairCombingCutFaceTraceCuts

open Set Function SimpleGraph
namespace Q23.Repair
namespace ParentDepth

variable {V : Type*} (D : ParentDepth V)

noncomputable def meet [Finite V] (u v : V) : V :=
  (D.exists_lca u v).choose

noncomputable def orderInf [Finite V] : SemilatticeInf V where
  __ := D.order
  inf := D.meet
  inf_le_left u v := (D.exists_lca u v).choose_spec.1
  inf_le_right u v := (D.exists_lca u v).choose_spec.2.1
  le_inf u v w hu hv := (D.exists_lca v w).choose_spec.2.2 u hu hv

theorem orderInf_depth [Finite V] :
    letI := D.orderInf
    StrictMono D.d := by
  letI := D.orderInf
  intro u v h
  obtain ⟨hle,hne⟩ := lt_iff_le_and_ne.mp h
  exact lt_of_le_of_ne (D.below_depth hle) (fun e => hne (D.below_eq_of_depth hle e))

theorem orderInf_ancestors [Finite V] :
    letI := D.orderInf
    AncestorsComparable V := by
  letI := D.orderInf
  intro w u v hu hv
  exact D.below_comparable hu hv

theorem orderInf_parent_lt [Finite V] :
    letI := D.orderInf
    ∀ ⦃v⦄, v ≠ D.root → D.p v < v := by
  letI := D.orderInf
  intro v hn
  refine lt_of_le_of_ne (D.parent_below v) ?_
  intro eq
  have ht := D.step v
  rw [eq] at ht
  have hzero : D.d v = 0 := by omega
  exact hn (D.zero_root _ hzero)

theorem orderInf_le_parent [Finite V] :
    letI := D.orderInf
    ∀ ⦃u v⦄, u < v → u ≤ D.p v := by
  letI := D.orderInf
  intro u v h
  exact D.below_parent h.le h.ne

/-- The exact shortest-root parent order of a connected face graph.
For a dual cotree its chosen parents are the actual cotree paths. -/
noncomputable def fromConnected {H : SimpleGraph V} (hc : H.Connected) (root : V) : ParentDepth V where
  root := root
  p := twoRootParent hc root root
  d := twoRootDistance H root root
  d_root := (twoRootDistance_zero_iff hc root root root).2 (Or.inl rfl)
  zero_root v h := ((twoRootDistance_zero_iff hc root root v).1 h).elim id id
  p_root := by
    rcases twoRootParent_spec hc root root root with ⟨_,h⟩ | ⟨_,h⟩
    · exact h
    · rw [(twoRootDistance_zero_iff hc root root root).2 (Or.inl rfl)] at h
      omega
  step := twoRootParent_height hc root root

theorem fromConnected_parent_edge {H : SimpleGraph V} (hc : H.Connected)
    (root : V) {x : V} (hx : x ≠ root) :
    H.Adj x ((fromConnected hc root).p x) := by
  rcases twoRootParent_spec hc root root x with ⟨h,_⟩ | ⟨h,_⟩
  · exact (hx ((fromConnected hc root).zero_root x h)).elim
  · exact h

end ParentDepth
end Q23.Repair
#print axioms Q23.Repair.ParentDepth.orderInf
#print axioms Q23.Repair.ParentDepth.fromConnected_parent_edge
