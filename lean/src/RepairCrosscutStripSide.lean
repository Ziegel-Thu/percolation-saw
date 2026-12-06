import RepairSchoenfliesClosedCrosscut
import RepairNormalizationBoundarySides

open Set
namespace Q23.Repair

private theorem open_in_closed_strip (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rintro _ ⟨s,_,rfl⟩
  exact ⟨s,rfl⟩

/-- If a nested cap meets the big cap's interior only on one side of a
proper row crosscut and its remaining boundary lies on the outer cap
boundary, then the other split disk is exactly the closed side strip. -/
theorem ClosedDiskCrosscutSides.other_side_of_cap
    {D K : JordanDisk} {P : Set Plane} (S : ClosedDiskCrosscutSides D P)
    (hsub : K.closedDisk ⊆ D.closedDisk)
    (hP : P ⊆ K.boundary) (hK : K.boundary ⊆ D.boundary ∪ P) :
    ∃ R : JordanDisk,
      R.closedDisk = (D.closedDisk \ K.closedDisk) ∪ P ∧
      R.openDisk = D.openDisk \ K.closedDisk := by
  have ho : K.openDisk ⊆ D.openDisk := by
    rw [← K.interior_closedDisk_eq_openDisk,← D.interior_closedDisk_eq_openDisk]
    exact interior_mono hsub
  have outP (x : Plane) (hx : x ∈ K.openDisk) : x ∉ P := by
    intro h
    have hb := hP h
    rw [K.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 hx
  have hs : K.openDisk ⊆ S.first.openDisk ∪ S.second.openDisk := by
    rw [← S.open_union]
    exact fun x h => ⟨ho h,outP x h⟩
  have restore (A : JordanDisk) (hA : A.openDisk ⊆ D.openDisk \ P)
      (ha : K.openDisk ⊆ A.openDisk) : A.openDisk = K.openDisk := by
    apply Subset.antisymm _ ha
    have hd : Disjoint A.openDisk K.boundary := by
      apply disjoint_left.mpr
      intro x hx hk
      rcases hK hk with h|h
      · rw [D.boundary_eq_closed_sdiff_open] at h
        exact h.2 (hA hx).1
      · exact (hA hx).2 h
    intro x hx
    by_contra hn
    have hxout : x ∉ K.closedDisk := by
      intro h
      apply disjoint_left.mp hd hx
      rw [K.boundary_eq_closed_sdiff_open]
      exact ⟨h,hn⟩
    obtain ⟨y,hy⟩ := K.openDisk_isConnected.nonempty
    exact K.connected_avoids_boundary_outside A.openDisk
      A.openDisk_isConnected.isPreconnected hd ⟨x,hx,hxout⟩ (ha hy) (open_in_closed_strip K hy)
  have finish (A R : JordanDisk) (hA : A.openDisk = K.openDisk)
      (hAB : A.closedDisk ∪ R.closedDisk = D.closedDisk)
      (hABP : A.closedDisk ∩ R.closedDisk = P)
      (hun : A.openDisk ∪ R.openDisk = D.openDisk \ P)
      (hr : R.openDisk ⊆ R.closedDisk \ P) :
      R.closedDisk = (D.closedDisk \ K.closedDisk) ∪ P ∧
        R.openDisk = D.openDisk \ K.closedDisk := by
    have he : A.closedDisk = K.closedDisk := by
      rw [← A.closure_openDisk,← K.closure_openDisk,hA]
    constructor
    · apply Subset.antisymm
      · intro x hx
        by_cases hp : x ∈ P
        · exact Or.inr hp
        · refine Or.inl ⟨hAB ▸ Or.inr hx,?_⟩
          exact fun h => hp (hABP ▸ ⟨he.symm ▸ h,hx⟩)
      · rintro x (⟨hx,hn⟩|hp)
        · have hu : x ∈ A.closedDisk ∪ R.closedDisk := hAB.symm ▸ hx
          exact hu.resolve_left (fun h => hn (he ▸ h))
        · exact (show x ∈ A.closedDisk ∩ R.closedDisk from hABP.symm ▸ hp).2
    · apply Subset.antisymm
      · intro x hx
        have hu : x ∈ D.openDisk \ P := hun ▸ Or.inr hx
        exact ⟨hu.1,fun h => (hr hx).2 (hABP ▸ ⟨he.symm ▸ h,(hr hx).1⟩)⟩
      · rintro x ⟨hx,hk⟩
        have hd : x ∈ D.openDisk \ P := ⟨hx,fun h => hk (by
          have hb := hP h
          rw [K.boundary_eq_closed_sdiff_open] at hb
          exact hb.1)⟩
        have hO : x ∈ A.openDisk ∪ R.openDisk := hun.symm ▸ hd
        exact hO.resolve_left (fun h => hk (open_in_closed_strip K (hA ▸ h)))
  have hfirst : S.first.openDisk ⊆ D.openDisk \ P := by rw [S.open_union]; exact subset_union_left
  have hsecond : S.second.openDisk ⊆ D.openDisk \ P := by rw [S.open_union]; exact subset_union_right
  rcases K.openDisk_isConnected.isPreconnected.subset_or_subset S.first.openDisk_isOpen
    S.second.openDisk_isOpen S.open_disjoint hs with h|h
  · exact ⟨S.second,finish _ _ (restore _ hfirst h) S.closed_union
      S.closed_inter S.open_union.symm (S.second_open_subset _ _)⟩
  · exact ⟨S.first,finish _ _ (restore _ hsecond h) ((union_comm _ _).trans S.closed_union)
      ((inter_comm _ _).trans S.closed_inter) ((union_comm _ _).trans S.open_union.symm)
      (S.first_open_subset _ _)⟩

#print axioms ClosedDiskCrosscutSides.other_side_of_cap
end Q23.Repair
