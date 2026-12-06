import RepairAdlerNoInternalGaps
import RepairConvexLinkageNoZero

open Set
namespace Q23.Repair

private theorem native_clipped_arc_injective {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) {a b : UnitInterval} (hab : a < b) :
    Function.Injective (f.subpath a b) := by
  intro s t h
  change f (Icc.convexComb a b s) = f (Icc.convexComb a b t) at h
  have he := congrArg Subtype.val (hf h)
  change (1 - s.val) * a.val + s.val * b.val =
    (1 - t.val) * a.val + t.val * b.val at he
  have hp : 0 < b.val - a.val := sub_pos.mpr hab
  have hm : (s.val - t.val) * (b.val - a.val) = 0 := by linarith only [he]
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hp.ne'))

/-- An actual disk segment is either supported on the outer boundary
(singleton clipping), or is a true simple arc with both ends on it. -/
theorem PathLinkage.diskSegment_boundary_or_true_arc {G : FiniteMultigraph}
    (L : PathLinkage G) (d : LocalDrawing G) (O : JordanDisk)
    (hlocal : ∀ e : G.Edge, e ∈ d.localEdges)
    (hends : ∀ i, d.vertexPoint (L.path i).start ∉ O.closedDisk ∧
      d.vertexPoint (L.path i).finish ∉ O.closedDisk)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image d) O) :
    W ⊆ O.boundary ∨ ∃ x y : Plane, ∃ f : Path x y,
      Function.Injective f ∧ range f = W ∧ x ∈ O.boundary ∧ y ∈ O.boundary := by
  obtain ⟨i,f,hf,_,a,b,hab,he,z,hz,hC⟩ := L.diskSegment_as_closed_parameter_interval d O hlocal hends hW
  have hbound := path_interval_component_endpoints_on_boundary f hf O
    (hends i).1 (hends i).2 hz hab (hC.symm.trans he)
  rcases hab.lt_or_eq with hlt | rfl
  · exact Or.inr ⟨f a,f b,f.subpath a b,native_clipped_arc_injective f hf hlt,
      (f.range_subpath_of_le a b hab).trans he.symm,hbound.1,hbound.2⟩
  · left
    rw [he,Icc_self,image_singleton]
    exact singleton_subset_iff.mpr hbound.1

/-- One step of the first-bad-level argument. This is the exact chord
shape at the next circle, not a reduced surrogate such as mere contact. -/
theorem convex_reduced_chord_shape_step {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G)
    (o i j : Fin n) (hio : i.val ≤ o.val) (hji : j.val+1 = i.val)
    (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ a, D.drawing.vertexPoint (L.path a).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle o).disk.closedDisk)
    (hred : ∀ a, Disjoint (L.path a).edgeSet (C.circle j).cycle.edgeSet)
    (hHit : ReducedEarBaseHit C L)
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
  · have hEmpty := adler_no_internal_semichords_of_base_hit C L j o (by omega)
      hlocal hends hred hHit hprev hW f hf hfW hxo hyo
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

/-- Full all-depth chord-shape clause on reduced configurations, with just
the explicit cheaper-ear-base hook still unproved here. -/
theorem convex_reduced_chord_shape_of_base_hit {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G)
    (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ o : Fin n, o.val + 1 = n → ∀ a,
      D.drawing.vertexPoint (L.path a).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle o).disk.closedDisk)
    (hred : ∀ j a, Disjoint (L.path a).edgeSet (C.circle j).cycle.edgeSet)
    (hHit : ReducedEarBaseHit C L) :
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
      exact (convex_reduced_chord_shape_step C L o i j hio hj htight hlocal
        (hends o ho) (hred j) hHit (ih j rfl hjo) hW).1
  intro W hW i hi
  have hio : i.val ≤ o.val := by have := i.isLt; omega
  refine ⟨hUnique i.val i rfl hio W hW,?_⟩
  intro X hX j hji
  exact (convex_reduced_chord_shape_step C L o i j hio hji htight hlocal (hends o ho)
    (hred j) hHit (hUnique j.val j rfl (by omega)) hW).2 X hX

#print axioms PathLinkage.diskSegment_boundary_or_true_arc
#print axioms convex_reduced_chord_shape_step
#print axioms convex_reduced_chord_shape_of_base_hit
end Q23.Repair
