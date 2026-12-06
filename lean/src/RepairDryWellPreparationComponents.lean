import RepairDryWellPreparationClosedBranches

open Set
namespace Q23.Repair

private theorem prep_path_preconnected {G : FiniteMultigraph} (d : LocalDrawing G)
    (P : GraphPath G) (hP : P.edgeSet ⊆ d.localEdges) : IsPreconnected (d.pathImage P) := by
  by_cases hp : 0 < P.length
  · obtain ⟨f,_,hf⟩ := d.drawn_path_arc P hp hP
    rw [← hf]
    exact isPreconnected_range f.continuous
  · rw [d.pathImage_eq_singleton_of_length_zero P (by omega)]
    exact isPreconnected_singleton

/-- A finite genuinely vertex-disjoint linkage with all its path images
in the disk has exactly those path images as whole-disc components. -/
theorem PathLinkage.diskSegments_eq_pathImage_range {G : FiniteMultigraph}
    (L : PathLinkage G) (D : LocalDiskEmbedding G)
    (hl : ∀ i, (L.path i).edgeSet ⊆ D.drawing.localEdges)
    (hclosed : ∀ i, D.drawing.pathImage (L.path i) ⊆ D.disk.closedDisk) :
    diskSegments (L.image D.drawing) D.disk =
      range (fun i => D.drawing.pathImage (L.path i)) := by
  let A := fun i => D.drawing.pathImage (L.path i)
  let U := L.image D.drawing ∩ D.disk.closedDisk
  have hsub (i : Fin L.count) : A i ⊆ U :=
    fun x hx => ⟨mem_iUnion.mpr ⟨i,hx⟩,hclosed i hx⟩
  have hcomponent (i : Fin L.count) (x : Plane) (hx : x ∈ A i) :
      connectedComponentIn U x = A i := by
    let R : Set Plane := ⋃ j : {j : Fin L.count // j ≠ i}, A j.val
    have hc : IsClosed (A i) := D.drawing.pathImage_isClosed _ (hl i)
    have hR : IsClosed R := isClosed_iUnion_of_finite fun j =>
      D.drawing.pathImage_isClosed _ (hl j.val)
    have hd : Disjoint (A i) R := by
      apply disjoint_left.mpr
      intro y hy hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact disjoint_left.mp (L.pathImage_disjoint D.drawing (Ne.symm j.property)) hy hj
    have hs : connectedComponentIn U x ⊆ A i ∪ R := by
      intro y hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp (connectedComponentIn_subset U x hy).1
      by_cases h : j = i
      · subst j
        exact Or.inl hj
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
    refine Subset.antisymm ?_ ((prep_path_preconnected D.drawing _ (hl i)).subset_connectedComponentIn hx (hsub i))
    intro y hy
    by_contra hn
    obtain ⟨z,_,hz⟩ := (isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn)
      (A i) R hc hR hs ⟨x,mem_connectedComponentIn (hsub i hx),hx⟩ ⟨y,hy,(hs hy).resolve_left hn⟩
    exact disjoint_left.mp hd hz.1 hz.2
  ext W
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
    exact ⟨i,(hcomponent i x hi).symm⟩
  · rintro ⟨i,rfl⟩
    let x := D.drawing.vertexPoint (L.path i).start
    have hx : x ∈ A i := Or.inl ⟨(L.path i).start,⟨0,rfl⟩,rfl⟩
    exact ⟨x,hsub i hx,(hcomponent i x hx).symm⟩

/-- The manuscript's whole-closed-disc components, with exact equality before
dangling terminal extensions; there is no cut at individual tangencies. -/
theorem croppedCycle_diskComponents {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} (S : GraphCycle G)
    (hExt : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk) :
    ∃ L : PathLinkage G,
      (∀ i, (L.path i).edgeSet ⊆ S.edgeSet ∩ D.drawing.localEdges) ∧
      (∀ i, D.drawing.pathImage (L.path i) ⊆ D.disk.closedDisk) ∧
      L.image D.drawing = D.drawing.cycleImage S ∩ D.disk.closedDisk ∧
      diskSegments (D.drawing.cycleImage S) D.disk =
        range (fun i => D.drawing.pathImage (L.path i)) := by
  obtain ⟨L,hE,hclosed,himg⟩ := croppedCycleBranches S hExt
  refine ⟨L,hE,hclosed,himg,?_⟩
  calc
    diskSegments (D.drawing.cycleImage S) D.disk =
        diskSegments (L.image D.drawing) D.disk := by
      unfold diskSegments
      rw [himg, inter_assoc, inter_self]
    _ = _ := L.diskSegments_eq_pathImage_range D
      (fun i => (hE i).trans inter_subset_right) hclosed

#print axioms PathLinkage.diskSegments_eq_pathImage_range
#print axioms croppedCycle_diskComponents
end Q23.Repair
