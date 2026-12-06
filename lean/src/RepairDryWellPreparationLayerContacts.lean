import RepairDryWellPreparationLegSuccessor
import RepairDryWellPreparationHalfChordInterval

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

theorem only_chord_eq_open {W : Set Plane} (D : JordanDisk) {X : Set Plane}
    (h : (diskChords W D).Subsingleton) (hx : X ∈ diskChords W D) :
    X = W ∩ D.openDisk := by
  apply Subset.antisymm
  · obtain ⟨x,_,rfl⟩ := hx
    exact connectedComponentIn_subset _ _
  · intro z hz
    have hZ : connectedComponentIn (W ∩ D.openDisk) z ∈ diskChords W D := ⟨z,hz,rfl⟩
    exact h hZ hx ▸ mem_connectedComponentIn hz

/-- Exact parameterization of any actual positive layer chord of one of the
auxiliary closed branches. Its trace is the full chord, not merely an arc
lying somewhere in the chord component. -/
theorem ActualConvexInputs.chord_eq_parametrized_openArc
    (Y : ActualConvexInputs C S) (o k : Fin r)
    (hO : (C.circle o).disk = D.disk) (hk : k.val ≤ o.val)
    (j : Fin Y.branches.count) {X : Set Plane}
    (hX : X ∈ diskChords (D.drawing.pathImage (Y.branches.path j)) (C.circle k).disk) :
    ∃ a b : Plane, ∃ f : Path a b, Function.Injective f ∧
      a ∈ (C.circle k).disk.boundary ∧ b ∈ (C.circle k).disk.boundary ∧
      range f ⊆ D.drawing.pathImage (Y.branches.path j) ∧
      range f \ {a,b} = X := by
  let W := D.drawing.pathImage (Y.branches.path j)
  let J := (C.circle k).disk
  let A := Y.ambient.drawing
  let q := Y.linkage.path (Y.index j)
  have hW : W ∈ diskSegments (Y.linkage.image A) (Y.cycles.circle o).disk := by
    change W ∈ diskSegments _ (C.circle o).disk
    rw [hO,Y.whole_disc_segments]
    exact ⟨j,rfl⟩
  have hends (i : Fin Y.linkage.count) :
      A.vertexPoint (Y.linkage.path i).start ∉ (Y.cycles.circle o).disk.closedDisk ∧
      A.vertexPoint (Y.linkage.path i).finish ∉ (Y.cycles.circle o).disk.closedDisk := by
    change _ ∉ (C.circle o).disk.closedDisk ∧ _ ∉ (C.circle o).disk.closedDisk
    rw [hO]
    exact Y.endpoints_outside i
  obtain ⟨p,hp,_,hL,hps,hpf,_,hPW,hPX⟩ :=
    diskChord_has_proper_chord Y.cycles Y.linkage Y.local_edges k o hk hends hW hX
  have hclip : A.pathImage q ∩ D.disk.closedDisk = W := Y.clips j
  have hOpen : J.openDisk ⊆ D.disk.closedDisk := by
    rcases lt_or_eq_of_le hk with h|h
    · apply (show J.openDisk ⊆ J.closedDisk by rw [← J.closure_openDisk]; exact subset_closure).trans
      have he := C.nesting k o h
      rw [hO] at he
      exact he.trans (by rw [← D.disk.closure_openDisk]; exact subset_closure)
    · have he : k = o := Fin.ext h
      subst k
      change (C.circle o).disk.openDisk ⊆ D.disk.closedDisk
      rw [hO,← D.disk.closure_openDisk]
      exact subset_closure
  have hpath : A.pathImage q ∩ J.openDisk = W ∩ J.openDisk := by
    rw [← hclip,inter_assoc,inter_eq_right.mpr hOpen]
  have hXq : X ∈ diskChords (A.pathImage q) J := by
    unfold diskChords
    change X ∈ Q23.Repair.components (A.pathImage q ∩ J.openDisk)
    rw [hpath]
    exact hX
  have hps' : A.vertexPoint p.start ∈ J.boundary :=
    ((Y.cycles.circle k).mem_boundary_iff_vertex _).mpr hps
  have hpf' : A.vertexPoint p.finish ∈ J.boundary :=
    ((Y.cycles.circle k).mem_boundary_iff_vertex _).mpr hpf
  have hq : 0 < q.length := by
    by_contra! h
    have hqS : q.start = q.finish := by
      apply congrArg q.vertex
      exact Fin.ext (by change 0 = q.length; omega)
    have hsame := (Y.has_leaves j).1.symm.trans (hqS.trans (Y.has_leaves j).2)
    have hBool := congrArg Prod.snd (Y.input.leafVertex_injective hsame)
    exact Bool.false_ne_true hBool
  have hEq := proper_subpath_in_chord_eq A J p q hp hq hL (fun e _ => Y.local_edges e)
    (hPW.trans (hclip ▸ inter_subset_left)) hps' hpf' hXq hPX
  obtain ⟨f,hf,him⟩ := A.drawn_path_arc p hp hL
  exact ⟨_,_,f,hf,hps',hpf',him.symm ▸ hPW,him.symm ▸ hEq⟩

/-- The half-chord clause forces all visits of a branch to the preceding
closed layer to occupy exactly one compact subinterval of the next chord.
This excludes extra isolated contacts separated from this interval. -/
theorem ActualConvexInputs.previous_closedLayer_single_interval
    (Y : ActualConvexInputs C S) (o z i k : Fin r)
    (ho : o.val+1 = r) (hz : z.val = 0)
    (hO : (C.circle o).disk = D.disk) (hk : k.val ≤ o.val)
    (hik : i.val+1 = k.val) (j : Fin Y.branches.count)
    (hc : ConvexLinkage Y.cycles Y.linkage)
    (hHit : (D.drawing.pathImage (Y.branches.path j) ∩ (C.circle i).disk.closedDisk).Nonempty) :
    ∃ a b : Plane, ∃ f : Path a b, ∃ s t : UnitInterval, Function.Injective f ∧
      0 < s.val ∧ s ≤ t ∧ t.val < 1 ∧
      range f ⊆ D.drawing.pathImage (Y.branches.path j) ∧
      D.drawing.pathImage (Y.branches.path j) ∩ (C.circle i).disk.closedDisk =
        f '' Icc s t := by
  let W := D.drawing.pathImage (Y.branches.path j)
  let B := (C.circle i).disk
  let J := (C.circle k).disk
  have hW : W ∈ diskSegments (Y.linkage.image Y.ambient.drawing) (Y.cycles.circle o).disk := by
    change W ∈ diskSegments _ (C.circle o).disk
    rw [hO,Y.whole_disc_segments]
    exact ⟨j,rfl⟩
  have hNest : B.closedDisk ⊆ J.openDisk := C.nesting i k (by omega)
  obtain ⟨x,hx,hxb⟩ := hHit
  let X := connectedComponentIn (W ∩ J.openDisk) x
  have hX : X ∈ diskChords W J := ⟨x,⟨hx,hNest hxb⟩,rfl⟩
  have hh := ((hc z o hz ho W hW).2.1 k (by omega))
  have hAll : X = W ∩ J.openDisk := only_chord_eq_open J hh.1 hX
  obtain ⟨_,L,R,hLR,hcomp⟩ := hh.2 X hX i hik
  obtain ⟨a,b,f,hf,ha,hb,hfw,hfi⟩ := Y.chord_eq_parametrized_openArc o k hO hk j hX
  have hNot {y : Plane} (hy : y ∈ J.boundary) : y ∉ B.closedDisk := by
    rw [J.boundary_eq_closed_sdiff_open] at hy
    exact fun h => hy.2 (hNest h)
  have hNonempty : (range f ∩ B.closedDisk).Nonempty := by
    have hhx : x ∈ X := hAll.symm ▸ ⟨hx,hNest hxb⟩
    have hxf : x ∈ range f \ {a,b} := hfi.symm ▸ hhx
    exact ⟨x,hxf.1,hxb⟩
  have hTwo : Q23.Repair.components ((range f \ {a,b}) \ B.closedDisk) = {L,R} := by
    rw [hfi]
    exact hcomp
  obtain ⟨s,t,hs,hst,ht,hfB⟩ :=
    preimage_eq_closedInterval_of_two_halfChords f hf B.closedDisk B.closedDisk_isClosed
      (hNot ha) (hNot hb) hNonempty ⟨L,R,hLR,hTwo⟩
  refine ⟨a,b,f,s,t,hf,hs,hst,ht,hfw,?_⟩
  apply Subset.antisymm
  · rintro p ⟨hp,hpb⟩
    have hpx : p ∈ X := hAll.symm ▸ ⟨hp,hNest hpb⟩
    have hpf : p ∈ range f \ {a,b} := hfi.symm ▸ hpx
    obtain ⟨u,rfl⟩ := hpf.1
    exact ⟨u,hfB ▸ hpb,rfl⟩
  · rintro p ⟨u,hu,rfl⟩
    exact ⟨hfw ⟨u,rfl⟩,(show u ∈ f ⁻¹' B.closedDisk from hfB.symm ▸ hu)⟩

#print axioms ActualConvexInputs.chord_eq_parametrized_openArc
#print axioms ActualConvexInputs.previous_closedLayer_single_interval
end PendantGraphInput
end Q23.Repair
