import RepairCombingCutFaceTraceCuts

open Set
namespace Q23.Repair

/-- A parent cut in the dual tree can be certified by an actual primal
separator. Both incident faces contain the endpoints of the dualized
edge. Every primal separator vertex lies on one of their two root paths
or on a fixed seam already included in all bags. -/
structure FaceTraceSeparator {J V : Type*} [PartialOrder J]
    (parent : J → J) (j : J) (corner : J → V → Prop)
    (desc : V → V → Prop) (fixed : Set V) where
  inside : Set V
  outside : Set V
  sep : Set V
  lhs : V
  rhs : V
  childL : corner j lhs
  childR : corner j rhs
  parentL : corner (parent j) lhs
  parentR : corner (parent j) rhs
  inside_corner : ∀ ⦃x v⦄, j ≤ x → corner x v → v ∈ inside
  outside_corner : ∀ ⦃x v⦄, ¬ j ≤ x → corner x v → v ∈ outside
  separator_trace : ∀ ⦃v⦄, v ∈ sep → v ∈ fixed ∨ desc v lhs ∨ desc v rhs
  fixed_down : ∀ ⦃u v⦄, v ∈ fixed → desc u v → u ∈ fixed
  desc_trans : ∀ ⦃u v w⦄, desc u v → desc v w → desc u w
  descendants_cross : ∀ ⦃u v w⦄, desc u v → desc u w →
    v ∈ inside → w ∈ outside → ∃ z ∈ sep, desc u z

theorem FaceTraceSeparator.end_faces
    {J V : Type*} [PartialOrder J] {parent : J → J} {j : J} {corner : J → V → Prop}
    {desc : V → V → Prop} {fixed : Set V}
    (S : FaceTraceSeparator parent j corner desc fixed)
    {u : V} (hu : u ∉ fixed) {x y : J} (hx : j ≤ x) (hy : ¬ j ≤ y)
    (hcx : ∃ v, corner x v ∧ desc u v) (hcy : ∃ v, corner y v ∧ desc u v) :
    (∃ v, corner j v ∧ desc u v) ∧ (∃ v, corner (parent j) v ∧ desc u v) := by
  obtain ⟨v,hvc,hvu⟩ := hcx
  obtain ⟨w,hwc,hwu⟩ := hcy
  obtain ⟨z,hzs,hzu⟩ := S.descendants_cross hvu hwu (S.inside_corner hx hvc)
    (S.outside_corner hy hwc)
  rcases S.separator_trace hzs with hfix | hl | hr
  · exact False.elim (hu (S.fixed_down hfix hzu))
  · exact ⟨⟨S.lhs,S.childL,S.desc_trans hzu hl⟩,⟨S.lhs,S.parentL,S.desc_trans hzu hl⟩⟩
  · exact ⟨⟨S.rhs,S.childR,S.desc_trans hzu hr⟩,⟨S.rhs,S.parentR,S.desc_trans hzu hr⟩⟩

theorem face_corner_desc_rooted_of_separators
    {J V : Type*} [SemilatticeInf J] [Finite J] (depth : J → ℕ) (hd : StrictMono depth)
    (root : J) (hr : ∀ j, root ≤ j) (parent : J → J)
    (hpar : ∀ ⦃j⦄, j ≠ root → parent j < j)
    (hcov : ∀ ⦃a j⦄, a < j → a ≤ parent j)
    (corner : J → V → Prop) (desc : V → V → Prop) (fixed : Set V)
    (choose_sep : ∀ j, j ≠ root → FaceTraceSeparator parent j corner desc fixed)
    (u : V) (hu : u ∉ fixed) (hne : ∃ j v, corner j v ∧ desc u v) :
    RootedBagSubtree {j | ∃ v, corner j v ∧ desc u v} := by
  refine rootedBagSubtree_of_parent_cuts depth hd root hr parent hpar hcov hne ?_
  intro j x y hj hx hy hjx hjy
  exact (choose_sep j hj).end_faces hu hjx hjy hx hy

end Q23.Repair
#print axioms Q23.Repair.face_corner_desc_rooted_of_separators
