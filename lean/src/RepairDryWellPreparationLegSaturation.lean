import RepairDryWellPreparationCollapseActual
import RepairDryWellPreparationLegs

open Set
namespace Q23.Repair
open Normalization
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r s : ℕ}
variable {C : NestedJordanCycles D r} {F : NestedJordanCycles D s} {S : GraphCycle G}

/-- An actual prepared proper leg is a saturated set for the genuine
internal-circle contact collapse: a contracted contact branch that meets
it lies wholly in the same closed old S component, and its strict
ambient location puts the entire fiber in the trimmed leg. -/
theorem ActualConvexInputs.preparedLeg_saturated (Y : ActualConvexInputs C S)
    (i : Fin Y.branches.count) (L : PreparedLeg (Y.branches.path i) D)
    (P : PhysicalPiecePartition F S)
    (hstrict : ∀ k, (F.circle k).disk.closedDisk ⊆ D.disk.openDisk)
    (X : BranchFiberCollapse P) :
    X.map ⁻¹' (X.map '' D.drawing.pathImage L.path) = D.drawing.pathImage L.path := by
  apply Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro x ⟨y,hy,hxy⟩
  rcases (X.fiber x y).mp hxy.symm with rfl|⟨j,hx,hyj⟩
  · exact hy
  by_cases hpos : 0 < (P.branch j).length
  swap
  · have he : P.physicalBranchImage j = {D.drawing.vertexPoint (P.branch j).start} :=
      D.drawing.pathImage_eq_singleton_of_length_zero _ (by omega)
    change x ∈ P.physicalBranchImage j at hx
    change y ∈ P.physicalBranchImage j at hyj
    rw [he,mem_singleton_iff] at hx hyj
    exact hx.trans hyj.symm ▸ hy
  obtain ⟨k,hkV,hkE⟩ := P.nontrivial_branch_in_one_circle j hpos
  have hBoundary : P.physicalBranchImage j ⊆ (F.circle k).disk.boundary := by
    change D.drawing.pathImage (P.branch j) ⊆ _
    rw [← (F.circle k).image_eq_boundary]
    rintro p (⟨v,hv,rfl⟩|hp)
    · exact Or.inl ⟨_,hkV hv,rfl⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hp
      obtain ⟨hE,hp⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hkE hE,hp⟩⟩)
  have hopen : P.physicalBranchImage j ⊆ D.disk.openDisk := by
    intro p hp
    have h := hBoundary hp
    rw [(F.circle k).disk.boundary_eq_closed_sdiff_open] at h
    exact hstrict k h.1
  let T := D.drawing.cycleImage S ∩ D.disk.closedDisk
  have hsub : P.physicalBranchImage j ⊆ T := by
    intro p hp
    refine ⟨?_,?_⟩
    · rcases hp with ⟨v,hv,rfl⟩|hp
      · exact Or.inl ⟨_,P.branch_in_S j hv,rfl⟩
      · obtain ⟨e,he⟩ := mem_iUnion.mp hp
        obtain ⟨hee,hp⟩ := mem_iUnion.mp he
        exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨(P.branch_zero j hee).1,hp⟩⟩)
    · rw [← D.disk.closure_openDisk]
      exact subset_closure (hopen hp)
  have hpre : IsPreconnected (P.physicalBranchImage j) := by
    obtain ⟨f,_,hf⟩ := D.drawing.drawn_path_arc (P.branch j) hpos (P.physicalBranch_edgesLocal j)
    change IsPreconnected (D.drawing.pathImage (P.branch j))
    rw [← hf]
    exact isPreconnected_range f.continuous
  have hWhole : D.drawing.pathImage (Y.branches.path i) ∈
      diskSegments (D.drawing.cycleImage S) D.disk :=
    Y.components.symm ▸ ⟨i,rfl⟩
  obtain ⟨p,_,hcomp⟩ := hWhole
  have hyW := L.image_subset hy
  have hyC : y ∈ connectedComponentIn T p := hcomp ▸ hyW
  have hPC := hpre.subset_connectedComponentIn hyj hsub
  rw [← connectedComponentIn_eq hyC,← hcomp] at hPC
  have hxin : x ∈ D.drawing.pathInterior L.path :=
    L.interior_exact.symm ▸ ⟨hPC hx,hopen hx⟩
  exact hxin.1

#print axioms ActualConvexInputs.preparedLeg_saturated
end PendantGraphInput
end Q23.Repair
