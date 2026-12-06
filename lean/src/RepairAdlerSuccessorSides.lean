import RepairSchoenfliesClosedCrosscut

open Set
namespace Q23.Repair

/-- A point of a closed side that lies in the original disk's open
interior and off the crosscut is an actual side-interior point. -/
theorem ClosedDiskCrosscutSides.first_open_of_inside
    {D : JordanDisk} {P : Set Plane} (S : ClosedDiskCrosscutSides D P)
    {x : Plane} (h : x ∈ S.first.closedDisk \ P) (hx : x ∈ D.openDisk) :
    x ∈ S.first.openDisk := by
  by_contra hn
  have hb : x ∈ S.first.boundary := by
    rw [S.first.boundary_eq_closed_sdiff_open]
    exact ⟨h.1,hn⟩
  rw [S.first_boundary] at hb
  rcases hb with ha | hp
  · have hd : x ∈ D.boundary := S.boundary_union ▸ Or.inl ha
    rw [D.boundary_eq_closed_sdiff_open] at hd
    exact hd.2 hx
  · exact h.2 hp

theorem ClosedDiskCrosscutSides.second_open_of_inside
    {D : JordanDisk} {P : Set Plane} (S : ClosedDiskCrosscutSides D P)
    {x : Plane} (h : x ∈ S.second.closedDisk \ P) (hx : x ∈ D.openDisk) :
    x ∈ S.second.openDisk := by
  by_contra hn
  have hb : x ∈ S.second.boundary := by
    rw [S.second.boundary_eq_closed_sdiff_open]
    exact ⟨h.1,hn⟩
  rw [S.second_boundary] at hb
  rcases hb with ha | hp
  · have hd : x ∈ D.boundary := S.boundary_union ▸ Or.inr ha
    rw [D.boundary_eq_closed_sdiff_open] at hd
    exact hd.2 hx
  · exact h.2 hp

/-- Swap the two sides without changing any disk or crosscut parameterization. -/
def ClosedDiskCrosscutSides.swapAdlerNamed {D : JordanDisk} {P : Set Plane}
    (S : ClosedDiskCrosscutSides D P) : ClosedDiskCrosscutSides D P :=
  ⟨S.second,S.first,S.secondArc,S.firstArc,(union_comm _ _).trans S.boundary_union,
    S.second_boundary,S.first_boundary,S.open_union.trans (union_comm _ _),S.open_disjoint.symm,
    (union_comm _ _).trans S.closed_union,(inter_comm _ _).trans S.closed_inter,
    S.second_component,S.first_component⟩

/-- Nested proper crosscuts choose the same sides. We label both splits so
that the first side contains a designated common inner point; the away
closed disk of the smaller cut is contained in the full cut's away disk. -/
theorem nested_crosscut_away_closedDisk_subset {O B : JordanDisk}
    {W P : Set Plane} (S : ClosedDiskCrosscutSides O W) (T : ClosedDiskCrosscutSides B P)
    (hBO : B.openDisk ⊆ O.openDisk) (hPW : P ⊆ W)
    (hWP : W ∩ B.openDisk ⊆ P) (hP : (P ∩ B.openDisk).Nonempty)
    {z : Plane} (hzB : z ∈ B.openDisk)
    (hzS : z ∈ S.first.closedDisk \ W) (hzT : z ∈ T.first.closedDisk \ P) :
    T.second.closedDisk ⊆ S.second.closedDisk := by
  have htS (A : Set Plane) (hA : A ⊆ B.openDisk \ P) :
      A ⊆ S.first.openDisk ∪ S.second.openDisk := by
    rw [← S.open_union]
    intro x hx
    exact ⟨hBO (hA hx).1,fun hw => (hA hx).2 (hWP ⟨hw,(hA hx).1⟩)⟩
  have htFirst : T.first.openDisk ⊆ B.openDisk \ P := by rw [T.open_union]; exact subset_union_left
  have htSecond : T.second.openDisk ⊆ B.openDisk \ P := by rw [T.open_union]; exact subset_union_right
  have hFirst : T.first.openDisk ⊆ S.first.openDisk :=
    T.first.openDisk_isConnected.isPreconnected.subset_left_of_subset_union
      S.first.openDisk_isOpen S.second.openDisk_isOpen S.open_disjoint (htS _ htFirst)
      ⟨z,T.first_open_of_inside hzT hzB,S.first_open_of_inside hzS (hBO hzB)⟩
  have hsAway : (S.second.openDisk ∩ B.openDisk).Nonempty := by
    obtain ⟨w,hwP,hwB⟩ := hP
    have hb : w ∈ S.second.boundary := S.second_boundary ▸ Or.inr (hPW hwP)
    rw [S.second_boundary] at hb
    have hcl : w ∈ closure S.second.openDisk := by
      rw [S.second.closure_openDisk]
      have hb' : w ∈ S.second.boundary := S.second_boundary.symm ▸ hb
      rw [S.second.boundary_eq_closed_sdiff_open] at hb'
      exact hb'.1
    rw [mem_closure_iff_nhds] at hcl
    obtain ⟨t,htB,htS⟩ := hcl B.openDisk (B.openDisk_isOpen.mem_nhds hwB)
    exact ⟨t,htS,htB⟩
  obtain ⟨u,huS,huB⟩ := hsAway
  have huP : u ∉ P := fun h => (S.second_open_subset O W huS).2 (hPW h)
  have huUnion : u ∈ T.first.openDisk ∪ T.second.openDisk := T.open_union ▸ ⟨huB,huP⟩
  have huT : u ∈ T.second.openDisk := huUnion.resolve_left (fun h =>
    Set.disjoint_left.mp S.open_disjoint (hFirst h) huS)
  have hSecond : T.second.openDisk ⊆ S.second.openDisk :=
    T.second.openDisk_isConnected.isPreconnected.subset_right_of_subset_union
      S.first.openDisk_isOpen S.second.openDisk_isOpen S.open_disjoint (htS _ htSecond)
      ⟨u,huT,huS⟩
  rw [← T.second.closure_openDisk,← S.second.closure_openDisk]
  exact closure_mono hSecond

/-- If a disjoint connected segment meets the away disk, then it stays
wholly in it and cannot meet the inner-side closure. -/
theorem connected_segment_contained_in_crosscut_away
    {O : JordanDisk} {W Inner V : Set Plane} (S : ClosedDiskCrosscutSides O W)
    (hV : IsConnected V) (hVO : V ⊆ O.closedDisk \ W)
    (hVmeet : (V ∩ S.second.closedDisk).Nonempty)
    (hInner : IsConnected Inner) (hInnerFirst : Inner ⊆ S.first.closedDisk \ W)
    (hInnerClosure : closure Inner ⊆ S.first.closedDisk) :
    V ⊆ awaySide O.closedDisk W Inner ∧ Disjoint V (closure Inner) := by
  obtain ⟨z,hzV,hzS⟩ := hVmeet
  have hside := S.second_component z ⟨hzS,(hVO hzV).2⟩
  have hV' := hV.isPreconnected.subset_connectedComponentIn hzV hVO
  rw [hside] at hV'
  have hInnerSub : Inner ⊆ O.closedDisk \ W := by
    intro x hx
    exact ⟨S.closed_union ▸ Or.inl (hInnerFirst hx).1,(hInnerFirst hx).2⟩
  rcases S.awaySide_eq_either hInner hInnerSub with ⟨hI,hA⟩ | ⟨hI,hA⟩
  · rw [hA]
    refine ⟨hV'.trans sdiff_subset,?_⟩
    apply Set.disjoint_left.mpr
    intro u hu huI
    exact (hV' hu).2 (S.closed_inter ▸ ⟨hInnerClosure huI,(hV' hu).1⟩)
  · obtain ⟨u,hu⟩ := hInner.nonempty
    exact False.elim ((hI hu).2 (S.closed_inter ▸ ⟨(hInnerFirst hu).1,(hI hu).1⟩))

#print axioms nested_crosscut_away_closedDisk_subset
#print axioms connected_segment_contained_in_crosscut_away
end Q23.Repair
