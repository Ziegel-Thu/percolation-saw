import RepairDryWellPreparationCollapsedContactCount

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

/-- Strictly inner retained family below the actual chosen outer circle. -/
def retainedPrefix (C : NestedJordanCycles D r) (o : Fin r) : NestedJordanCycles D o.val where
  circle i := C.circle (i.castLE (Nat.le_of_lt o.isLt))
  disks_in_disk i := C.disks_in_disk _
  nesting i j h := C.nesting _ _ h
  vertices_disjoint i j h := C.vertices_disjoint _ _ (fun he => h (Fin.ext (congrArg (fun p : Fin r => p.val) he)))

theorem retainedPrefix_strict (C : NestedJordanCycles D r) (o : Fin r)
    (hO : (C.circle o).disk = D.disk) (i : Fin o.val) :
    ((retainedPrefix C o).circle i).disk.closedDisk ⊆ D.disk.openDisk := by
  change (C.circle (i.castLE (Nat.le_of_lt o.isLt))).disk.closedDisk ⊆ D.disk.openDisk
  rw [← hO]
  exact C.nesting _ _ i.isLt

def ActualConvexInputs.EnteringBranches (Y : ActualConvexInputs C S) :=
  {i : Fin Y.branches.count //
    (D.drawing.pathImage (Y.branches.path i) ∩ D.disk.openDisk).Nonempty}

instance (Y : ActualConvexInputs C S) : Finite Y.EnteringBranches :=
  Finite.of_injective (fun i : Y.EnteringBranches => i.val) Subtype.val_injective

/-- For each actual branch entering the circle, its old proper leg and
genuine least retained contact layer. -/
structure OldPreparedLegData (Y : ActualConvexInputs C S) (o : Fin r)
    (j : Y.EnteringBranches) where
  leg : PreparedLeg (Y.branches.path j.val) D
  level : Fin o.val
  hits_level : (D.drawing.pathImage (Y.branches.path j.val) ∩
    ((retainedPrefix C o).circle level).disk.boundary).Nonempty
  misses_lower : ∀ k : Fin o.val, k.val < level.val →
    D.drawing.pathImage (Y.branches.path j.val) ∩
      ((retainedPrefix C o).circle k).disk.boundary = ∅

theorem ActualConvexInputs.exists_oldPreparedLegData
    (Y : ActualConvexInputs C S) (o z : Fin r) (ho : o.val+1 = r) (hz : z.val = 0)
    (hop : 0 < o.val) (hO : (C.circle o).disk = D.disk)
    (hc : ConvexLinkage Y.cycles Y.linkage) (j : Y.EnteringBranches) :
    Nonempty (OldPreparedLegData Y o j) := by
  classical
  let W := D.drawing.pathImage (Y.branches.path j.val)
  obtain ⟨L⟩ := Y.preparedLeg_of_convex o z ho hz hop hO hc j.val j.property
  have hW : W ∈ diskSegments (Y.linkage.image Y.ambient.drawing) (Y.cycles.circle o).disk := by
    change W ∈ diskSegments _ (C.circle o).disk
    rw [hO,Y.whole_disc_segments]
    exact ⟨j.val,rfl⟩
  obtain ⟨x,hx⟩ := j.property
  let X := connectedComponentIn (W ∩ D.disk.openDisk) x
  have hX : X ∈ diskChords W (Y.cycles.circle o).disk := by
    change X ∈ diskChords W (C.circle o).disk
    rw [hO]
    exact ⟨x,hx,rfl⟩
  let p : Fin o.val := ⟨o.val-1,by omega⟩
  have hpred : (p.castLE (Nat.le_of_lt o.isLt)).val + 1 = o.val := by dsimp [p]; omega
  have hp := (((hc z o hz ho W hW).2.1 o hop).2 X hX
    (p.castLE (Nat.le_of_lt o.isLt)) hpred).1
  let E : Finset (Fin o.val) := Finset.univ.filter
    (fun k => (W ∩ ((retainedPrefix C o).circle k).disk.boundary).Nonempty)
  have hpE : p ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
  have hE : E.Nonempty := ⟨p,hpE⟩
  let k := E.min' hE
  have hk := E.min'_mem hE
  refine ⟨⟨L,k,(Finset.mem_filter.mp hk).2,?_⟩⟩
  intro q hq
  apply not_nonempty_iff_eq_empty.mp
  intro h
  have hqE : q ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hmin := Finset.min'_le E q hqE
  exact not_le_of_gt hq hmin

/-- Every strictly higher retained layer has a genuine open visit, from
nesting and the actual first boundary hit. -/
theorem OldPreparedLegData.higher_open_visit {Y : ActualConvexInputs C S} {o : Fin r}
    {j : Y.EnteringBranches} (L : OldPreparedLegData Y o j) (k : Fin o.val)
    (hk : L.level.val < k.val) :
    (D.drawing.pathImage (Y.branches.path j.val) ∩
      ((retainedPrefix C o).circle k).disk.openDisk).Nonempty := by
  obtain ⟨p,hp,hb⟩ := L.hits_level
  have hB := ((retainedPrefix C o).circle L.level).disk.boundary_eq_closed_sdiff_open
  rw [hB] at hb
  exact ⟨p,hp,(retainedPrefix C o).nesting L.level k hk hb.1⟩

#print axioms ActualConvexInputs.exists_oldPreparedLegData
#print axioms OldPreparedLegData.higher_open_visit
end PendantGraphInput
end Q23.Repair
