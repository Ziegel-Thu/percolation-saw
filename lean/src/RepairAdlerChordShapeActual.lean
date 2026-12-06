import RepairAdlerReducedChordShape
import RepairConvexEarCheapness

open Set
namespace Q23.Repair

/-- Cheapness forces a distinct whole linkage path on the trimmed ear
base. Only Case A is needed, even when there are shared circle edges. -/
theorem adler_no_internal_semichords_of_cheapness
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G)
    (j o : Fin n) (hjo : j.val < o.val)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ i, D.drawing.vertexPoint (L.path i).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle o).disk.closedDisk)
    (hcheap : CheapestPairedLinkage C L)
    (hprev : ∀ W ∈ diskSegments (L.image D.drawing) (C.circle o).disk,
      (diskChords W (C.circle j).disk).Subsingleton)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image D.drawing) (C.circle o).disk)
    {x y : Plane} (f : Path x y) (hf : Function.Injective f) (hRange : range f = W) :
    IsEmpty (LinkageInternalSemichord (C.circle j).disk f) := by
  let A := (C.circle j).disk
  let O := (C.circle o).disk
  have hFinite := finite_semichords_of_diskSegment C L hlocal j o hW f hf hRange
  have hWsub : W ⊆ L.image D.drawing ∩ O.closedDisk := by
    obtain ⟨v,_,rfl⟩ := hW
    exact connectedComponentIn_subset _ _
  refine ⟨fun g₀ => ?_⟩
  obtain ⟨g,R,hR⟩ := exists_minimal_indexed_semichord_ear_of_finite A f hf hFinite ⟨g₀⟩
  have hYsubW : g.traceClosed ⊆ W := by
    rintro _ ⟨t,ht,rfl⟩
    rw [← hRange]
    exact ⟨t,rfl⟩
  have hAs : A.closedDisk ⊆ O.openDisk := C.nesting j o hjo
  have hOc : O.openDisk ⊆ O.closedDisk := by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩
  have hU : R.glued.closedDisk ⊆ O.closedDisk := R.glued_subset_of_trace_subset O
    (hAs.trans hOc) (hYsubW.trans (hWsub.trans inter_subset_right))
  obtain ⟨i,t,hit,hiW,z,hzt,hzA,_⟩ :=
    ear_base_hit_other_path_of_cheap_linkage C L hlocal hcheap j o hW f hf hRange g R
  have hzAB : z ∈ A.closedDisk ∩ R.ear.closedDisk := R.closed_inter ▸ hzA
  have hzO : z ∈ O.closedDisk := hOc (hAs hzAB.1)
  have hzL : z ∈ L.image D.drawing := mem_iUnion.mpr ⟨t,hzt⟩
  let P := connectedComponentIn (L.image D.drawing ∩ O.closedDisk) z
  have hzP : z ∈ P := mem_connectedComponentIn ⟨hzL,hzO⟩
  have hP : P ∈ diskSegments (L.image D.drawing) O := ⟨z,⟨hzL,hzO⟩,rfl⟩
  have hPW : P ≠ W := by
    intro he
    exact Set.disjoint_left.mp (L.pathImage_disjoint D.drawing (i := i) (j := t) (Ne.symm hit))
      (hiW (he ▸ hzP)) hzt
  exact adler_ear_hits_other_segment_impossible_below_first_bad C L j o hjo R.ear R.glued
    hlocal hends hW hP hPW hU R.closed_union R.open_disjoint
    (R.exposed.symm ▸ hYsubW) ⟨z,hzP,hzAB⟩ (hprev P hP)

/-- One step of the first-bad-level argument. This is the exact chord
shape at the next circle, not a reduced surrogate such as mere contact. -/
theorem convex_actual_chord_shape_step {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G)
    (o i j : Fin n) (hio : i.val ≤ o.val) (hji : j.val+1 = i.val)
    (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ a, D.drawing.vertexPoint (L.path a).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle o).disk.closedDisk)
    (hcheap : CheapestPairedLinkage C L)
    (hprev : ∀ W ∈ diskSegments (L.image D.drawing) (C.circle o).disk,
      (diskChords W (C.circle j).disk).Subsingleton)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image D.drawing) (C.circle o).disk) :
    (diskChords W (C.circle i).disk).Subsingleton ∧
      ∀ X ∈ diskChords W (C.circle i).disk,
        ∃ Y Z : Set Plane, Y ≠ Z ∧
          components (X \ (C.circle j).disk.closedDisk) = {Y,Z} := by
  let A := (C.circle j).disk
  let B := (C.circle i).disk
  let O := (C.circle o).disk
  have hNested : A.closedDisk ⊆ B.openDisk := C.nesting j i (by omega)
  have hBO : B.openDisk ⊆ O.openDisk := by
    by_cases h : i = o
    · subst o
      exact Subset.rfl
    · have hlt : i.val < o.val := lt_of_le_of_ne hio (fun he => h (Fin.ext he))
      exact (show B.openDisk ⊆ B.closedDisk from by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩).trans
        (C.nesting i o hlt)
  rcases L.diskSegment_boundary_or_true_arc D.drawing O hlocal hends hW with hbd | ⟨x,y,f,hf,hfW,hxo,hyo⟩
  · have hempty : diskChords W B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro X ⟨z,⟨hzW,hzB⟩,hr⟩
      have hz := hbd hzW
      rw [O.boundary_eq_closed_sdiff_open] at hz
      exact hz.2 (hBO hzB)
    change (diskChords W B).Subsingleton ∧
      ∀ X ∈ diskChords W B, ∃ Y Z : Set Plane, Y ≠ Z ∧ components (X \ A.closedDisk) = {Y,Z}
    rw [hempty]
    simp
  · have hEmpty := adler_no_internal_semichords_of_cheapness C L j o (by omega)
      hlocal hends hcheap hprev hW f hf hfW
    have hConn := linkage_closed_contact_set_ordConnected_of_no_internal A f hf hEmpty
    have hxB : x ∉ B.openDisk := by
      rw [O.boundary_eq_closed_sdiff_open] at hxo
      exact fun h => hxo.2 (hBO h)
    have hyB : y ∉ B.openDisk := by
      rw [O.boundary_eq_closed_sdiff_open] at hyo
      exact fun h => hyo.2 (hBO h)
    have hcontact : ∀ X ∈ components (range f ∩ B.openDisk), (X ∩ A.closedDisk).Nonempty := by
      intro X hX
      rw [hfW] at hX
      obtain ⟨z,hzX,hzA⟩ := convex_per_chord_preceding_contact C L htight hlocal o i j
        hio hji hends hW hX
      rw [A.boundary_eq_closed_sdiff_open] at hzA
      exact ⟨z,hzX,hzA.1⟩
    change (components (W ∩ B.openDisk)).Subsingleton ∧
      ∀ X ∈ components (W ∩ B.openDisk),
        ∃ Y Z : Set Plane, Y ≠ Z ∧ components (X \ A.closedDisk) = {Y,Z}
    rw [← hfW]
    exact ⟨linkage_upper_chords_unique_of_lower_closed_interval A B f hNested hConn hcontact,
      fun X hX => linkage_chord_has_exactly_two_semichords_of_lower_closed_interval A B f hf
        hNested hConn hxB hyB hX (hcontact X hX)⟩

/-- Full all-depth chord-shape clause with the original graph assumptions.
No reduction premise is required. -/
theorem convex_actual_chord_shape {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G)
    (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ o : Fin n, o.val + 1 = n → ∀ a,
      D.drawing.vertexPoint (L.path a).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle o).disk.closedDisk)
    (hcheap : CheapestPairedLinkage C L) :
    ConvexChordShape C L := by
  intro o ho
  have hUnique (k : ℕ) :
      ∀ (i : Fin n), i.val = k → i.val ≤ o.val →
        ∀ W ∈ diskSegments (L.image D.drawing) (C.circle o).disk,
          (diskChords W (C.circle i).disk).Subsingleton := by
    induction k with
    | zero =>
      intro i hi _ W hW
      have hh := convex_no_zero_chords_on_segments C L htight hlocal i o hi (hends o ho) W hW
      have he : diskChords W (C.circle i).disk = ∅ := by
        unfold diskChords components
        rw [hh]
        ext x
        simp
      rw [he]
      exact subsingleton_empty
    | succ k ih =>
      intro i hi hio W hW
      let j : Fin n := ⟨k,by have := i.isLt; omega⟩
      have hj : j.val + 1 = i.val := by change k+1=i.val; omega
      have hjo : j.val ≤ o.val := by omega
      exact (convex_actual_chord_shape_step C L o i j hio hj htight hlocal
        (hends o ho) hcheap (ih j rfl hjo) hW).1
  intro W hW i hi
  have hio : i.val ≤ o.val := by have := i.isLt; omega
  refine ⟨hUnique i.val i rfl hio W hW,?_⟩
  intro X hX j hji
  exact (convex_actual_chord_shape_step C L o i j hio hji htight hlocal (hends o ho)
    hcheap (hUnique j.val j rfl (by omega)) hW).2 X hX

#print axioms adler_no_internal_semichords_of_cheapness
#print axioms convex_actual_chord_shape_step
#print axioms convex_actual_chord_shape
end Q23.Repair
