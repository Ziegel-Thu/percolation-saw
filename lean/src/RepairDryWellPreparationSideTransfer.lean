import RepairSchoenfliesClosedCrosscut

open Set
namespace Q23.Repair

private theorem prep_open_subset_closed (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rw [← D.closure_openDisk]
  exact subset_closure

/-- Within either Jordan side, deleting extra points on the original
boundary does not separate a retained boundary point from the open side. -/
private theorem dryPreparation_sideWithBoundary {D A : JordanDisk} {W : Set Plane}
    (hA : A.closedDisk ⊆ D.closedDisk) (ho : Disjoint A.openDisk W)
    {x : Plane} (hx : x ∈ A.closedDisk \ W) :
    A.openDisk ⊆ connectedComponentIn (D.closedDisk \ W) x := by
  let U := A.openDisk ∪ {x}
  have hpre : IsPreconnected U := by
    apply A.openDisk_isConnected.isPreconnected.subset_closure subset_union_left
    rw [A.closure_openDisk]
    intro y hy
    rcases hy with hy|hy
    · exact prep_open_subset_closed A hy
    · rw [mem_singleton_iff.mp hy]
      exact hx.1
  have hU : U ⊆ D.closedDisk \ W := by
    intro y hy
    rcases hy with hy|hy
    · exact ⟨hA (prep_open_subset_closed A hy),fun h => disjoint_left.mp ho hy h⟩
    · rw [mem_singleton_iff.mp hy]
      exact ⟨hA hx.1,hx.2⟩
  exact subset_union_left.trans (hpre.subset_connectedComponentIn (Or.inr (mem_singleton x)) hU)

/-- Exact direction needed for successor-order transport from a *whole*
closed-disc branch to its trimmed proper leg. This does not pretend that
the enlarged whole-branch and trimmed-leg obstacles are identical. -/
theorem ClosedDiskCrosscutSides.awaySide_of_boundary_fringe_subset
    {D : JordanDisk} {P W Inner : Set Plane} (S : ClosedDiskCrosscutSides D P)
    (hPW : P ⊆ W) (hfringe : W \ P ⊆ D.boundary)
    (hI : IsConnected Inner) (hi : Inner ⊆ D.openDisk \ P) :
    awaySide D.closedDisk W Inner ⊆ awaySide D.closedDisk P Inner := by
  have hICS : Inner ⊆ D.closedDisk \ P := fun z hz =>
    ⟨prep_open_subset_closed D (hi hz).1,(hi hz).2⟩
  have hn (z : Plane) (hz : z ∈ D.openDisk \ P) : z ∉ W := by
    intro hw
    have hh := hfringe ⟨hw,hz.2⟩
    rw [D.boundary_eq_closed_sdiff_open] at hh
    exact hh.2 hz.1
  have hOA : S.first.openDisk ⊆ D.openDisk \ P := by rw [S.open_union]; exact subset_union_left
  have hOB : S.second.openDisk ⊆ D.openDisk \ P := by rw [S.open_union]; exact subset_union_right
  have hdA : Disjoint S.first.openDisk W := disjoint_left.mpr fun z hz => hn z (hOA hz)
  have hdB : Disjoint S.second.openDisk W := disjoint_left.mpr fun z hz => hn z (hOB hz)
  have hA : S.first.closedDisk ⊆ D.closedDisk := by rw [← S.closed_union]; exact subset_union_left
  have hB : S.second.closedDisk ⊆ D.closedDisk := by rw [← S.closed_union]; exact subset_union_right
  have hcomp₂ (x : Plane) :
      connectedComponentIn (D.closedDisk \ W) x ⊆
        connectedComponentIn (D.closedDisk \ P) x :=
    connectedComponentIn_mono x (fun y hy => ⟨hy.1,fun h => hy.2 (hPW h)⟩)
  intro z hz
  obtain ⟨x,hx⟩ := mem_iUnion.mp hz
  obtain ⟨hx,hz⟩ := mem_iUnion.mp hx
  obtain ⟨hd,hz⟩ := mem_iUnion.mp hz
  have hxc : x ∈ D.closedDisk \ P := ⟨hx.1,fun h => hx.2 (hPW h)⟩
  have hxc' := hx.1
  rw [← S.closed_union] at hxc'
  obtain ⟨v,hv⟩ := hI.nonempty
  have hvopen := hi hv
  rw [S.open_union] at hvopen
  rcases S.awaySide_eq_either hI hICS with ⟨hIF,hside⟩|⟨hIF,hside⟩
  · rw [hside]
    have hxB : x ∈ S.second.closedDisk := by
      rcases hxc' with hxA|hxB
      · have hvA : v ∈ S.first.openDisk := hvopen.resolve_right (by
          intro hvB
          have hh : v ∈ P := by
            rw [← S.closed_inter]
            exact ⟨(hIF hv).1,(S.second_open_subset D P hvB).1⟩
          exact (hIF hv).2 hh)
        exact False.elim (disjoint_left.mp hd
          (dryPreparation_sideWithBoundary hA hdA ⟨hxA,hx.2⟩ hvA) hv)
      · exact hxB
    have hc := hcomp₂ x
    rw [S.second_component x ⟨hxB,hxc.2⟩] at hc
    exact closure_minimal (hc.trans sdiff_subset) S.second.closedDisk_isClosed hz
  · rw [hside]
    have hxA : x ∈ S.first.closedDisk := by
      rcases hxc' with hxA|hxB
      · exact hxA
      · have hvB : v ∈ S.second.openDisk := hvopen.resolve_left (by
          intro hvA
          have hh : v ∈ P := by
            rw [← S.closed_inter]
            exact ⟨(S.first_open_subset D P hvA).1,(hIF hv).1⟩
          exact (hIF hv).2 hh)
        exact False.elim (disjoint_left.mp hd
          (dryPreparation_sideWithBoundary hB hdB ⟨hxB,hx.2⟩ hvB) hv)
    have hc := hcomp₂ x
    rw [S.first_component x ⟨hxA,hxc.2⟩] at hc
    exact closure_minimal (hc.trans sdiff_subset) S.first.closedDisk_isClosed hz

#print axioms ClosedDiskCrosscutSides.awaySide_of_boundary_fringe_subset
end Q23.Repair
