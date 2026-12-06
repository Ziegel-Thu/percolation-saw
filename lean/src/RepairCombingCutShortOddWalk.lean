import RepairCombingCutWalkParity

open SimpleGraph
namespace Q23.Repair

theorem frontierWalkParity_append {V : Type*} {H : SimpleGraph V} (label : V → V → ZMod 2)
    {x y z : V} (p : H.Walk x y) (q : H.Walk y z) :
    frontierWalkParity label (p.append q) =
      frontierWalkParity label p + frontierWalkParity label q := by
  induction p with
  | nil => simp [frontierWalkParity]
  | cons e p ih => simp [frontierWalkParity,ih,add_assoc]

theorem frontierWalkParity_reverse {V : Type*} {H : SimpleGraph V} (label : V → V → ZMod 2)
    (hs : ∀ x y, label x y = label y x) {x y : V} (p : H.Walk x y) :
    frontierWalkParity label p.reverse = frontierWalkParity label p := by
  induction p with
  | nil => rfl
  | @cons u v w e p ih =>
    simp only [Walk.reverse_cons,frontierWalkParity_append,frontierWalkParity,ih,add_zero]
    rw [hs v u,add_comm]

/-- An odd walk supported in a rooted subgraph of radius D yields a
closed odd walk of length at most 2*D+1 in the same subgraph. Applied
in an induced ball, the conclusion does not leave that ball. Removing
backtracks and repeated vertices to obtain an embedded simple noose is
a separate step. -/
theorem frontierWalkParity_short_closed {V : Type*} {H : SimpleGraph V}
    (label : V → V → ZMod 2) (hs : ∀ x y, label x y = label y x)
    (root : V) (D : ℕ) (P : ∀ v, H.Walk root v) (hP : ∀ v, (P v).length ≤ D)
    {x : V} (w : H.Walk x x) (hw : frontierWalkParity label w ≠ 0) :
    ∃ q : H.Walk root root, q.length ≤ 2*D+1 ∧ frontierWalkParity label q ≠ 0 := by
  let f (v : V) := frontierWalkParity label (P v)
  obtain ⟨u,v,e,he⟩ := frontierWalkParity_closed_switch_nonzero_edge label f w hw
  refine ⟨(P u).append (Walk.cons e (P v).reverse),?_,?_⟩
  · rw [Walk.length_append,Walk.length_cons,Walk.length_reverse]
    have hU := hP u
    have hV := hP v
    omega
  · convert he using 1
    simp only [frontierWalkParity_append,frontierWalkParity,frontierWalkParity_reverse label hs,
      frontierSwitchLabels,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,f]
    ring

end Q23.Repair
#print axioms Q23.Repair.frontierWalkParity_short_closed
