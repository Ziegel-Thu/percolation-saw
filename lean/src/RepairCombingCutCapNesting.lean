import RepairCombingCutCapDescentStep

open Set
namespace Q23.Repair

/-- Swap the names of the two actual crosscut sides, without changing
either side or their boundary traces. -/
def ClosedDiskCrosscutSides.swap {D : JordanDisk} {P : Set Plane}
    (S : ClosedDiskCrosscutSides D P) : ClosedDiskCrosscutSides D P where
  first := S.second
  second := S.first
  firstArc := S.secondArc
  secondArc := S.firstArc
  boundary_union := (union_comm _ _).trans S.boundary_union
  first_boundary := S.second_boundary
  second_boundary := S.first_boundary
  open_union := S.open_union.trans (union_comm _ _)
  open_disjoint := S.open_disjoint.symm
  closed_union := (union_comm _ _).trans S.closed_union
  closed_inter := (inter_comm _ _).trans S.closed_inter
  first_component := S.second_component
  second_component := S.first_component

/-- For two disk crosscuts, if the newer crosscut lies inside the old first
closed side and the same inner marker belongs to both second OPEN sides,
then both selected ordinary first sides are nested. This inclusion compares
the literal original Jordan disk realizations. -/
theorem ClosedDiskCrosscutSides.first_nested_of_shared_second_marker
    {D : JordanDisk} {P Q : Set Plane}
    (S : ClosedDiskCrosscutSides D P) (T : ClosedDiskCrosscutSides D Q)
    (hQ : Q ⊆ S.first.closedDisk)
    {z : Plane} (hzS : z ∈ S.second.openDisk) (hzT : z ∈ T.second.openDisk) :
    T.first.closedDisk ⊆ S.first.closedDisk := by
  have hS₂O : S.second.openDisk ⊆ D.openDisk := by
    intro x hx
    have h : x ∈ S.first.openDisk ∪ S.second.openDisk := Or.inr hx
    rw [← S.open_union] at h
    exact h.1
  have hS₂A : Disjoint S.second.openDisk S.first.closedDisk := by
    apply Set.disjoint_left.mpr
    intro x hx ho
    have h := S.second_open_subset D P hx
    exact h.2 (S.closed_inter ▸ ⟨ho,h.1⟩)
  have hS₂ : S.second.openDisk ⊆ T.second.openDisk ∪ T.first.openDisk := by
    rw [union_comm,← T.open_union]
    exact fun x hx => ⟨hS₂O hx,fun h => Set.disjoint_left.mp hS₂A hx (hQ h)⟩
  have hsecondOpen := S.second.openDisk_isConnected.isPreconnected.subset_left_of_subset_union
    T.second.openDisk_isOpen T.first.openDisk_isOpen T.open_disjoint.symm hS₂
    ⟨z,hzS,hzT⟩
  have hsecond : S.second.closedDisk ⊆ T.second.closedDisk := by
    rw [← S.second.closure_openDisk,← T.second.closure_openDisk]
    exact closure_mono hsecondOpen
  have hfirst : T.first.openDisk ⊆ S.first.closedDisk := by
    intro x hx
    have hx' : x ∈ T.first.closedDisk := (T.first_open_subset D Q hx).1
    have hxD : x ∈ D.closedDisk := T.closed_union ▸ Or.inl hx'
    have h : x ∈ S.first.closedDisk ∪ S.second.closedDisk := S.closed_union.symm ▸ hxD
    refine h.resolve_right ?_
    intro hS
    have hq : x ∈ Q := T.closed_inter ▸ ⟨hx',hsecond hS⟩
    exact (T.first_open_subset D Q hx).2 hq
  rw [← T.first.closure_openDisk]
  exact closure_minimal hfirst S.first.closedDisk_isClosed

/-- A whole connected protected set disjoint from the crosscut is inside
one open side, enabling canonical naming of the other ordinary side. -/
theorem ClosedDiskCrosscutSides.exists_ordinary_side
    {D : JordanDisk} {P H : Set Plane} (S : ClosedDiskCrosscutSides D P)
    (hH : IsPreconnected H) (hsub : H ⊆ D.openDisk \ P) :
    ∃ T : ClosedDiskCrosscutSides D P,
      (T.first = S.first ∧ T.second = S.second ∨ T.first = S.second ∧ T.second = S.first) ∧
      H ⊆ T.second.openDisk := by
  rw [S.open_union] at hsub
  rcases hH.subset_or_subset S.first.openDisk_isOpen S.second.openDisk_isOpen
      S.open_disjoint hsub with h | h
  · exact ⟨S.swap,Or.inr ⟨rfl,rfl⟩,h⟩
  · exact ⟨S,Or.inl ⟨rfl,rfl⟩,h⟩

/-- An actual Jordan cap with contour contained in the outer boundary
and the crosscut is the ordinary first side, provided it contains the
crosscut in its boundary and excludes a marker of the other open side. -/
theorem ClosedDiskCrosscutSides.first_eq_closedDisk_of_ordinary
    {D : JordanDisk} {P : Set Plane} (S : ClosedDiskCrosscutSides D P)
    (B : JordanDisk) (hP : P ⊆ B.boundary) (hB : B.boundary ⊆ D.boundary ∪ P)
    {z : Plane} (hz : z ∈ S.second.openDisk) (hzB : z ∉ B.closedDisk) :
    S.first.closedDisk = B.closedDisk := by
  have hBcl : B.closedDisk ⊆ D.closedDisk := by
    apply B.closedDisk_subset_of_boundary_subset D
    intro x hx
    rcases hB hx with h | h
    · exact (D.boundary_eq_closed_sdiff_open ▸ h).1
    · have h' : x ∈ S.first.closedDisk ∩ S.second.closedDisk := S.closed_inter.symm ▸ h
      exact S.closed_union ▸ Or.inl h'.1
  have hBopen := JordanDisk.openDisk_subset_of_closedDisk_subset hBcl
  have hcov : B.openDisk ⊆ S.first.openDisk ∪ S.second.openDisk := by
    rw [← S.open_union]
    exact fun x hx => ⟨hBopen hx,fun hp => (B.boundary_eq_closed_sdiff_open ▸ hP hp).2 hx⟩
  have hS₁ : S.first.openDisk ⊆ D.openDisk \ P := by rw [S.open_union]; exact subset_union_left
  have hS₂ : S.second.openDisk ⊆ D.openDisk \ P := by rw [S.open_union]; exact subset_union_right
  have avoid (C : JordanDisk) (h : C.openDisk ⊆ D.openDisk \ P) :
      Disjoint C.openDisk B.boundary := by
    apply Set.disjoint_left.mpr
    intro x hx ho
    rcases hB ho with ho | ho
    · exact (D.boundary_eq_closed_sdiff_open ▸ ho).2 (h hx).1
    · exact (h hx).2 ho
  have hs (C : JordanDisk) (h : C.openDisk ⊆ D.openDisk \ P)
      (hmeet : (B.openDisk ∩ C.openDisk).Nonempty) : C.openDisk ⊆ B.openDisk := by
    intro x hx
    by_contra h'
    have h'' : x ∉ B.closedDisk := by
      intro hh
      exact Set.disjoint_left.mp (avoid C h) hx
        (B.boundary_eq_closed_sdiff_open.symm ▸ ⟨hh,h'⟩)
    have ho := B.connected_avoids_boundary_outside C.openDisk
      C.openDisk_isConnected.isPreconnected (avoid C h) ⟨x,hx,h''⟩
    obtain ⟨y,hy,hy'⟩ := hmeet
    exact ho hy' (combing_openDisk_subset_closedDisk _ hy)
  obtain ⟨x,hx⟩ := B.openDisk_isConnected.nonempty
  rcases B.openDisk_isConnected.isPreconnected.subset_or_subset S.first.openDisk_isOpen
      S.second.openDisk_isOpen S.open_disjoint hcov with h | h
  · have h' := hs S.first hS₁ ⟨x,hx,h hx⟩
    rw [← S.first.closure_openDisk,← B.closure_openDisk,Subset.antisymm h' h]
  · have h' := hs S.second hS₂ ⟨x,hx,h hx⟩
    exact (hzB (combing_openDisk_subset_closedDisk _ (h' hz))).elim

/-- Nesting stated for the concrete ordinary caps produced by the original
outer work circle. The certificates need not select the side labels in
advance; the common excluded inner marker determines the label. -/
theorem ordinary_cap_closedDisk_nested_of_inner_crosscut
    {D : JordanDisk} {P Q : Set Plane}
    (S : ClosedDiskCrosscutSides D P) (T : ClosedDiskCrosscutSides D Q)
    (B C : JordanDisk)
    (hPB : P ⊆ B.boundary) (hB : B.boundary ⊆ D.boundary ∪ P)
    (hQC : Q ⊆ C.boundary) (hC : C.boundary ⊆ D.boundary ∪ Q)
    (hQ : Q ⊆ B.closedDisk)
    {z : Plane} (hz : z ∈ D.openDisk) (hzB : z ∉ B.closedDisk) (hzC : z ∉ C.closedDisk) :
    C.closedDisk ⊆ B.closedDisk := by
  have hp : z ∉ P := fun hp => hzB (B.boundary_eq_closed_sdiff_open ▸ hPB hp).1
  have hq : z ∉ Q := fun hq => hzC (C.boundary_eq_closed_sdiff_open ▸ hQC hq).1
  obtain ⟨S',_,hSz⟩ := S.exists_ordinary_side
    (H := {z}) isPreconnected_singleton (fun x hx => (mem_singleton_iff.mp hx).symm ▸ ⟨hz,hp⟩)
  obtain ⟨T',_,hTz⟩ := T.exists_ordinary_side
    (H := {z}) isPreconnected_singleton (fun x hx => (mem_singleton_iff.mp hx).symm ▸ ⟨hz,hq⟩)
  have hBS := S'.first_eq_closedDisk_of_ordinary B hPB hB (hSz rfl) hzB
  have hCT := T'.first_eq_closedDisk_of_ordinary C hQC hC (hTz rfl) hzC
  have h' := S'.first_nested_of_shared_second_marker T' (hBS.symm ▸ hQ) (hSz rfl) (hTz rfl)
  rwa [hBS,hCT] at h'

#print axioms ClosedDiskCrosscutSides.first_nested_of_shared_second_marker
#print axioms ClosedDiskCrosscutSides.exists_ordinary_side
#print axioms ordinary_cap_closedDisk_nested_of_inner_crosscut
end Q23.Repair
