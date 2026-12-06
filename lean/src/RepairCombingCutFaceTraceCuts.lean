import RepairCombingCutFaceBags

open Set
namespace Q23.Repair

/-- To establish the running intersection for a face bag, it suffices
to test each rooted parent cut. If the indicated faces occur on both
sides of a cut, the two ends of its attaching edge must occur. The
attaching edge need not be represented by an arbitrary path. -/
theorem rootedBagSubtree_of_parent_cuts
    {J : Type*} [SemilatticeInf J] [Finite J]
    (d : J → ℕ) (hd : StrictMono d) (root : J) (hr : ∀ j, root ≤ j)
    (parent : J → J)
    (hpar : ∀ ⦃j⦄, j ≠ root → parent j < j)
    (hcov : ∀ ⦃a j⦄, a < j → a ≤ parent j)
    {S : Set J} (hne : S.Nonempty)
    (hcuts : ∀ ⦃j x y⦄, j ≠ root → x ∈ S → y ∈ S → j ≤ x → ¬ j ≤ y →
      j ∈ S ∧ parent j ∈ S) : RootedBagSubtree S := by
  classical
  apply rootedBagSubtree_of_inf_interval d hd hne
  · intro x y hx hy
    by_cases he : x ⊓ y = x
    · simpa only [he] using hx
    letI : Fintype J := Fintype.ofFinite J
    let cand : Finset J := Finset.univ.filter (fun z => x ⊓ y < z ∧ z ≤ x)
    have hmem : ∀ z, z ∈ cand ↔ x ⊓ y < z ∧ z ≤ x := by simp [cand]
    have he' : x ⊓ y < x := lt_of_le_of_ne inf_le_left he
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image cand d ⟨x,(hmem x).2 ⟨he',le_rfl⟩⟩
    obtain ⟨hij,hjx⟩ := (hmem j).1 hj
    have hjr : j ≠ root := fun h => (not_lt_of_ge (hr (x ⊓ y))) (h ▸ hij)
    have hyj : ¬ j ≤ y := fun hjy => (not_lt_of_ge (le_inf hjx hjy)) hij
    obtain ⟨_,hp⟩ := hcuts hjr hx hy hjx hyj
    have hle := hcov hij
    have h_eq : x ⊓ y = parent j := by
      by_contra h
      have hlt := lt_of_le_of_ne hle h
      have hpx := (hpar hjr).le.trans hjx
      exact (not_lt_of_ge (hmin _ ((hmem _).2 ⟨hlt,hpx⟩))) (hd (hpar hjr))
    rw [h_eq]; exact hp
  · intro x y z hx hy hxz hzy
    by_cases h : x = z
    · rw [← h]; exact hx
    have hxz' := lt_of_le_of_ne hxz h
    have hzr : z ≠ root := fun h' => (not_lt_of_ge (hr x)) (h' ▸ hxz')
    exact (hcuts hzr hy hx hzy (not_le_of_gt hxz')).1

end Q23.Repair
#print axioms Q23.Repair.rootedBagSubtree_of_parent_cuts
