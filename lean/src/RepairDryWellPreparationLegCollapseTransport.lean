import RepairDryWellPreparationAwaySideCollapse
import RepairDryWellPreparationLegSaturation

open Set
namespace Q23.Repair
open Normalization
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r s : ℕ}
variable {C : NestedJordanCycles D r} {F : NestedJordanCycles D s} {S : GraphCycle G}
variable {P : PhysicalPiecePartition F S} {T : Set G.Vertex} {hT : TerminalCycle G T S}
variable {A : SpanningSeams P} {K : ∀ i, CircleOrderCertificate P i}

private theorem contact_branch_image_connected (j : P.quotientGraph.Vertex) :
    IsConnected (P.physicalBranchImage j) := by
  by_cases hpos : 0 < (P.branch j).length
  · obtain ⟨f,_,hf⟩ := D.drawing.drawn_path_arc (P.branch j) hpos (P.physicalBranch_edgesLocal j)
    change IsConnected (D.drawing.pathImage (P.branch j))
    rw [← hf]
    exact isConnected_range f.continuous
  · change IsConnected (D.drawing.pathImage (P.branch j))
    rw [D.drawing.pathImage_eq_singleton_of_length_zero _ (by omega)]
    exact isConnected_singleton

theorem internalCollapse_fibers_connected (X : InternalContactCollapse P T hT A K) :
    ∀ y, IsConnected (X.collapse.map ⁻¹' ({y} : Set Plane)) := by
  intro y
  obtain ⟨x,rfl⟩ := X.surjective y
  by_cases hx : ∃ j, x ∈ P.physicalBranchImage j
  · obtain ⟨j,hx⟩ := hx
    have he : X.collapse.map ⁻¹' ({X.collapse.map x} : Set Plane) = P.physicalBranchImage j := by
      ext z
      change X.collapse.map z = X.collapse.map x ↔ z ∈ P.physicalBranchImage j
      constructor
      · intro h
        rcases (X.collapse.fiber _ _).mp h with rfl|⟨k,hzk,hxk⟩
        · exact hx
        by_cases hkj : k = j
        · exact hkj ▸ hzk
        · exact (disjoint_left.mp (P.physicalBranch_image_disjoint hkj) hxk hx).elim
      · intro h
        exact (X.collapse.fiber _ _).mpr (Or.inr ⟨j,h,hx⟩)
    rw [he]
    exact contact_branch_image_connected j
  · have he : X.collapse.map ⁻¹' ({X.collapse.map x} : Set Plane) = {x} := by
      ext z
      change X.collapse.map z = X.collapse.map x ↔ z = x
      constructor
      · intro h
        rcases (X.collapse.fiber _ _).mp h with h|⟨j,_,hj⟩
        · exact h
        · exact (hx ⟨j,hj⟩).elim
      · rintro rfl
        rfl
    rw [he]
    exact isConnected_singleton

private theorem internalCollapse_closed_saturated (X : InternalContactCollapse P T hT A K) :
    X.collapse.map ⁻¹' (X.collapse.map '' D.disk.closedDisk) = D.disk.closedDisk := by
  apply Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro z ⟨w,hw,hzw⟩
  by_contra hz
  have hzo : z ∉ D.disk.openDisk := by
    intro h
    apply hz
    rw [← D.disk.closure_openDisk]
    exact subset_closure h
  have hm := X.preserves_closed hw
  rw [hzw,X.fixed_outside_open z hzo] at hm
  exact hz hm

private theorem internalCollapse_closed_image (X : InternalContactCollapse P T hT A K) :
    X.collapse.map '' D.disk.closedDisk = D.disk.closedDisk := by
  apply Subset.antisymm
  · rintro z ⟨w,hw,rfl⟩
    exact X.preserves_closed hw
  · intro z hz
    obtain ⟨w,rfl⟩ := X.surjective z
    by_cases hw : w ∈ D.disk.openDisk
    · have hz' : w ∈ D.disk.closedDisk := by
        rw [← D.disk.closure_openDisk]
        exact subset_closure hw
      exact ⟨w,hz',rfl⟩
    · have hw' : w ∈ D.disk.closedDisk := X.fixed_outside_open w hw ▸ hz
      exact ⟨w,hw',rfl⟩

/-- Exact ordinary-side transport for an actual prepared old proper leg.
The side law is available before accounting for the new graph path labels. -/
theorem ActualConvexInputs.preparedLeg_awaySide_image_eq
    (Y : ActualConvexInputs C S) (j : Fin Y.branches.count) (L : PreparedLeg (Y.branches.path j) D)
    (X : InternalContactCollapse P T hT A K)
    (hstrict : ∀ k, (F.circle k).disk.closedDisk ⊆ D.disk.openDisk)
    (i : Fin s) :
    X.collapse.map '' awaySide D.disk.closedDisk (D.drawing.pathImage L.path)
      (F.circle i).disk.openDisk =
    awaySide D.disk.closedDisk (X.collapse.map '' D.drawing.pathImage L.path)
      (X.circleDisk i).openDisk := by
  have hi : X.collapse.map ⁻¹' (X.collapse.map '' (F.circle i).disk.openDisk) =
      (F.circle i).disk.openDisk := by
    apply Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro z ⟨w,hw,hz⟩
    exact ((X.collapse.circle_regions_saturated i).1 _ _ hz).mp hw
  have h := image_awaySide_of_closed_monotone X.collapse.continuous X.proper.isClosedMap
    X.surjective (internalCollapse_fibers_connected X) (internalCollapse_closed_saturated X)
    (Y.preparedLeg_saturated j L P hstrict X.collapse) hi
  rwa [internalCollapse_closed_image X,← X.circleOpen i] at h

/-- No new point of circle contact is created by the collapse: the quotient
contact set is literally the image of the old actual contact set. -/
theorem ActualConvexInputs.preparedLeg_contact_image_eq
    (Y : ActualConvexInputs C S) (j : Fin Y.branches.count) (L : PreparedLeg (Y.branches.path j) D)
    (X : InternalContactCollapse P T hT A K)
    (hstrict : ∀ k, (F.circle k).disk.closedDisk ⊆ D.disk.openDisk)
    (i : Fin s) :
    X.collapse.map '' (D.drawing.pathImage L.path ∩ (F.circle i).disk.boundary) =
      (X.collapse.map '' D.drawing.pathImage L.path) ∩ (X.circleDisk i).boundary := by
  rw [X.circleBoundary i]
  apply Subset.antisymm (image_inter_subset _ _ _) ?_
  rintro y ⟨hleg,hcircle⟩
  obtain ⟨z,hz,rfl⟩ := hcircle
  have hz' : z ∈ X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L.path) := hleg
  have hzL : z ∈ D.drawing.pathImage L.path :=
    Y.preparedLeg_saturated j L P hstrict X.collapse ▸ hz' 
  exact ⟨z,⟨hzL,hz⟩,rfl⟩

#print axioms ActualConvexInputs.preparedLeg_awaySide_image_eq
#print axioms ActualConvexInputs.preparedLeg_contact_image_eq
end PendantGraphInput
end Q23.Repair
