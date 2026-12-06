import RepairDryWellPreparationContactSplit

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

private theorem conv_branch_mem_outer_segments (Y : ActualConvexInputs C S)
    (o : Fin r) (hO : (C.circle o).disk = D.disk) (j : Fin Y.branches.count) :
    D.drawing.pathImage (Y.branches.path j) ∈
      diskSegments (Y.linkage.image Y.ambient.drawing) (Y.cycles.circle o).disk := by
  change _ ∈ diskSegments _ (C.circle o).disk
  rw [hO,Y.whole_disc_segments]
  exact ⟨j,rfl⟩

/-- No entry into the first circle contacted by a closed branch. An entry
would force the preceding contact in the genuine convexity statement. -/
theorem ActualConvexInputs.first_contact_no_interior
    (Y : ActualConvexInputs C S) (o z h : Fin r)
    (ho : o.val+1 = r) (hz : z.val = 0) (hO : (C.circle o).disk = D.disk)
    (j : Fin Y.branches.count) (hc : ConvexLinkage Y.cycles Y.linkage)
    (hMiss : ∀ t : Fin r, t.val < h.val →
      D.drawing.pathImage (Y.branches.path j) ∩ (C.circle t).disk.boundary = ∅) :
    D.drawing.pathImage (Y.branches.path j) ∩ (C.circle h).disk.openDisk = ∅ := by
  let W := D.drawing.pathImage (Y.branches.path j)
  let J := (C.circle h).disk
  have hcx := hc z o hz ho W (conv_branch_mem_outer_segments Y o hO j)
  by_cases hzero : h.val = 0
  · have he : h = z := Fin.ext (hzero.trans hz.symm)
    subst h
    exact hcx.1
  · apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    let X := connectedComponentIn (W ∩ J.openDisk) p
    have hX : X ∈ diskChords W J := ⟨p,hp,rfl⟩
    let t : Fin r := ⟨h.val-1,by have := h.isLt; omega⟩
    have ht : t.val + 1 = h.val := by dsimp [t]; omega
    obtain ⟨x,hx⟩ := (((hcx.2.1 h (by omega)).2 X hX t ht).1)
    have hE := hMiss t (by dsimp [t]; omega)
    change x ∈ W ∩ (C.circle t).disk.boundary at hx
    exact (hE ▸ hx).elim

/-- The first hit is exactly one nonempty closed contact interval, with
the degenerate one-vertex tangency still allowed before suppression. -/
theorem ActualConvexInputs.first_contact_closed_interval
    (Y : ActualConvexInputs C S) (o z h : Fin r)
    (ho : o.val+1 = r) (hz : z.val = 0) (hO : (C.circle o).disk = D.disk)
    (hh : h.val < o.val)
    (j : Fin Y.branches.count) (hc : ConvexLinkage Y.cycles Y.linkage)
    (hHit : (D.drawing.pathImage (Y.branches.path j) ∩ (C.circle h).disk.boundary).Nonempty)
    (hMiss : ∀ t : Fin r, t.val < h.val →
      D.drawing.pathImage (Y.branches.path j) ∩ (C.circle t).disk.boundary = ∅) :
    ∃ a b : Plane, ∃ f : Path a b, ∃ s t : UnitInterval, Function.Injective f ∧
      s ≤ t ∧ D.drawing.pathImage (Y.branches.path j) ∩ (C.circle h).disk.boundary =
        f '' Icc s t := by
  let k : Fin r := ⟨h.val+1,by have := o.isLt; omega⟩
  have kh : k.val ≤ o.val := by dsimp [k]; omega
  have hnone := Y.first_contact_no_interior o z h ho hz hO j hc hMiss
  obtain ⟨x,hx,hxb⟩ := hHit
  have hxc : x ∈ (C.circle h).disk.closedDisk := by
    rw [(C.circle h).disk.boundary_eq_closed_sdiff_open] at hxb
    exact hxb.1
  obtain ⟨a,b,f,s,t,hf,_,hst,_,_,hK⟩ := Y.previous_closedLayer_single_interval o z h k
    ho hz hO kh rfl j hc ⟨x,hx,hxc⟩
  refine ⟨a,b,f,s,t,hf,hst,?_⟩
  rw [← hK,(C.circle h).disk.boundary_eq_closed_sdiff_open]
  apply Subset.antisymm
  · rintro y ⟨hy,hyc,_⟩
    exact ⟨hy,hyc⟩
  · rintro y ⟨hy,hyc⟩
    exact ⟨hy,hyc,fun hyopen => (hnone ▸ (show y ∈ D.drawing.pathImage (Y.branches.path j) ∩ (C.circle h).disk.openDisk from ⟨hy,hyopen⟩)).elim⟩

/-- Every strictly higher retained layer has exactly two separated physical
closed contact intervals on the same branch. The proof explicitly excludes
detached interior or exterior tangencies. -/
theorem ActualConvexInputs.higher_contact_two_closed_intervals
    (Y : ActualConvexInputs C S) (o z i : Fin r)
    (ho : o.val+1 = r) (hz : z.val = 0) (hO : (C.circle o).disk = D.disk)
    (hip : 0 < i.val) (hio : i.val < o.val)
    (j : Fin Y.branches.count) (hc : ConvexLinkage Y.cycles Y.linkage)
    (hVisit : (D.drawing.pathImage (Y.branches.path j) ∩ (C.circle i).disk.openDisk).Nonempty) :
    ∃ a b : Plane, ∃ f : Path a b, ∃ s t u v : UnitInterval, Function.Injective f ∧
      s ≤ u ∧ u < v ∧ v ≤ t ∧
      D.drawing.pathImage (Y.branches.path j) ∩ (C.circle i).disk.boundary =
        f '' Icc s u ∪ f '' Icc v t := by
  let k : Fin r := ⟨i.val+1,by have := o.isLt; omega⟩
  let W := D.drawing.pathImage (Y.branches.path j)
  let B := (C.circle i).disk
  have hOpenC : B.openDisk ⊆ B.closedDisk := by rw [← B.closure_openDisk]; exact subset_closure
  obtain ⟨x,hx,hxo⟩ := hVisit
  let X := connectedComponentIn (W ∩ B.openDisk) x
  have hX : X ∈ diskChords W B := ⟨x,⟨hx,hxo⟩,rfl⟩
  have hU := ((hc z o hz ho W (conv_branch_mem_outer_segments Y o hO j)).2.1 i hip).1
  have hAll : X = W ∩ B.openDisk := only_chord_eq_open B hU hX
  have hCon : IsConnected (W ∩ B.openDisk) := hAll ▸ (isConnected_connectedComponentIn_iff.mpr ⟨hx,hxo⟩)
  obtain ⟨a,b,f,s,t,hf,hs,_,ht,hfW,hK⟩ := Y.previous_closedLayer_single_interval o z i k
    ho hz hO (by dsimp [k]; omega) rfl j hc ⟨x,hx,hOpenC hxo⟩
  let U := f ⁻¹' B.openDisk
  have hUI : IsOpen U := B.openDisk_isOpen.preimage f.continuous
  have hU : U ⊆ Icc s t := by
    intro q hq
    have hh : f q ∈ W ∩ B.closedDisk := ⟨hfW ⟨q,rfl⟩,hOpenC hq⟩
    rw [hK] at hh
    obtain ⟨p,hp,he⟩ := hh
    exact hf he ▸ hp
  have hUimg : f '' U = W ∩ B.openDisk := by
    apply Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      exact ⟨hfW ⟨q,rfl⟩,hq⟩
    · rintro y ⟨hy,hyB⟩
      have hh : y ∈ W ∩ B.closedDisk := ⟨hy,hOpenC hyB⟩
      rw [hK] at hh
      obtain ⟨q,_,rfl⟩ := hh
      exact ⟨q,hyB,rfl⟩
  have hUCon : IsConnected U := by
    have hemb := (f.continuous.isClosedEmbedding hf).isEmbedding
    exact ⟨by
      have hh := hCon.nonempty
      rw [← hUimg] at hh
      obtain ⟨y,q,hq,_⟩ := hh
      exact ⟨q,hq⟩,
      hemb.isInducing.isPreconnected_image.mp (hUimg.symm ▸ hCon.isPreconnected)⟩
  obtain ⟨u,v,hsu,huv,hvt,_,hdiff⟩ :=
    compact_parameter_sdiff_open_eq_two_closed hs ht U hUI hUCon hU
  refine ⟨a,b,f,s,t,u,v,hf,hsu,huv,hvt,?_⟩
  change W ∩ B.boundary = _
  rw [B.boundary_eq_closed_sdiff_open,← inter_sdiff_assoc,hK]
  have heq : f '' Icc s t \ B.openDisk = f '' (Icc s t \ U) := by
    ext y
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,hn⟩
      exact ⟨q,⟨hq,hn⟩,rfl⟩
    · rintro ⟨q,⟨hq,hn⟩,rfl⟩
      exact ⟨⟨q,hq,rfl⟩,hn⟩
  rw [heq,hdiff,image_union]

#print axioms ActualConvexInputs.first_contact_closed_interval
#print axioms ActualConvexInputs.higher_contact_two_closed_intervals
end PendantGraphInput
end Q23.Repair
