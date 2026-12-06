import RepairDryWellPreparationLegs
import RepairDryWellPreparationSideTransfer

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

/-- Convex successor order transfers from a whole closed-disc branch to
the actual trimmed proper legs. The intervening boundary fringes do not
change the interior side relevant to the successor. -/
theorem ActualConvexInputs.preparedLeg_successor
    (Y : ActualConvexInputs C S) (o z : Fin r) (ho : o.val + 1 = r) (hz : z.val = 0)
    (hop : 0 < o.val) (hO : (C.circle o).disk = D.disk)
    (hc : ConvexLinkage Y.cycles Y.linkage) (i : Fin Y.branches.count)
    (L : PreparedLeg (Y.branches.path i) D) (h : Fin r) (hh : h.val+1 < o.val)
    (hHit : (D.drawing.pathImage (Y.branches.path i) ∩ (C.circle h).disk.boundary).Nonempty)
    (hMiss : ∀ k : Fin r, k.val < h.val →
      D.drawing.pathImage (Y.branches.path i) ∩ (C.circle k).disk.boundary = ∅) :
    ∃ (j : Fin Y.branches.count) (M : PreparedLeg (Y.branches.path j) D)
      (next : Fin r), j ≠ i ∧ next.val = h.val+1 ∧
        D.drawing.pathImage M.path ⊆ awaySide D.disk.closedDisk
          (D.drawing.pathImage L.path) (C.circle z).disk.openDisk ∧
        (D.drawing.pathImage M.path ∩ (C.circle next).disk.boundary).Nonempty := by
  let W := D.drawing.pathImage (Y.branches.path i)
  have hW : W ∈ diskSegments (Y.linkage.image Y.ambient.drawing) (Y.cycles.circle o).disk := by
    change _ ∈ diskSegments _ (C.circle o).disk
    rw [hO,Y.whole_disc_segments]
    exact ⟨i,rfl⟩
  have hCut := hc z o hz ho W hW
  obtain ⟨V,hV,hne,hAway,next,hnext,⟨p,hp,hpn⟩,_⟩ :=
    hCut.2.2 h (by omega) hHit hMiss
  have hV' : V ∈ diskSegments (Y.linkage.image Y.ambient.drawing) D.disk := by
    change V ∈ diskSegments _ (C.circle o).disk at hV
    rwa [hO] at hV
  rw [Y.whole_disc_segments] at hV'
  obtain ⟨j,rfl⟩ := hV'
  have hj : j ≠ i := fun e => hne (e ▸ rfl)
  have hn : next.val < o.val := by omega
  have hnextD : (C.circle next).disk.closedDisk ⊆ D.disk.openDisk := hO ▸ C.nesting next o hn
  have hpD : p ∈ D.disk.openDisk := hnextD (by
    change p ∈ (C.circle next).disk.boundary at hpn
    rw [(C.circle next).disk.boundary_eq_closed_sdiff_open] at hpn
    exact hpn.1)
  obtain ⟨M⟩ := Y.preparedLeg_of_convex o z ho hz hop hO hc j ⟨p,hp,hpD⟩
  obtain ⟨Sides⟩ := D.drawing.exists_drawn_closedCrosscutSides D.disk L.path
    L.positive L.edges_local L.start_boundary L.finish_boundary
    (L.interior_exact.symm ▸ inter_subset_right)
  have hInner : (C.circle z).disk.openDisk ⊆ D.disk.openDisk \ D.drawing.pathImage L.path := by
    intro x hx
    have hzlt : z.val < o.val := by omega
    have hxC : x ∈ (C.circle z).disk.closedDisk := by
      rw [← (C.circle z).disk.closure_openDisk]
      exact subset_closure hx
    refine ⟨hO ▸ C.nesting z o hzlt hxC,?_⟩
    intro hxp
    have hn : x ∈ W ∩ (C.circle z).disk.openDisk := ⟨L.image_subset hxp,hx⟩
    have he : W ∩ (C.circle z).disk.openDisk = ∅ := hCut.1
    exact (he ▸ hn).elim
  have hA : D.drawing.pathImage (Y.branches.path j) ⊆
      awaySide D.disk.closedDisk W (C.circle z).disk.openDisk := by
    change _ ⊆ awaySide (C.circle o).disk.closedDisk W (C.circle z).disk.openDisk at hAway
    rwa [hO] at hAway
  have hS := Sides.awaySide_of_boundary_fringe_subset L.image_subset
    (L.fringe_boundary (Y.branch_closed i)) (C.circle z).disk.openDisk_isConnected hInner
  refine ⟨j,M,next,hj,hnext,M.image_subset.trans (hA.trans hS),?_⟩
  have hpm : p ∈ D.drawing.pathInterior M.path := M.interior_exact.symm ▸ ⟨hp,hpD⟩
  exact ⟨p,hpm.1,hpn⟩

#print axioms ActualConvexInputs.preparedLeg_successor
end PendantGraphInput
end Q23.Repair
