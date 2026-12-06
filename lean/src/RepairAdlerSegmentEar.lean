import RepairAdlerEarTopology
import RepairLinkageClip
import Mathlib.Topology.Subpath

open Set
namespace Q23.Repair

private theorem injective_subpath_of_lt {x y : Plane} (f : Path x y)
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

/-- The nonempty-ear obstruction acts on the original geometric disk segments
and yields actual distinct disk chords, not components of an assumed arc.
The ear union may touch the outer clipping circle; exteriority of the
segment endpoints then follows from avoidance of the exposed ear arc. -/
theorem adler_ear_forces_two_actual_chords {G : FiniteMultigraph}
    (L : PathLinkage G) (d : LocalDrawing G) (outer A B U : JordanDisk)
    (hlocal : ∀ e : G.Edge, e ∈ d.localEdges)
    (hends : ∀ i, d.vertexPoint (L.path i).start ∉ outer.closedDisk ∧
      d.vertexPoint (L.path i).finish ∉ outer.closedDisk)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image d) outer)
    (hinner : U.closedDisk ⊆ outer.closedDisk)
    (hAstr : A.closedDisk ⊆ outer.openDisk)
    (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk)
    (hdis : Disjoint A.openDisk B.openDisk)
    (havoid : Disjoint W (U.boundary ∩ B.closedDisk))
    (hcontact : (W ∩ (A.closedDisk ∩ B.closedDisk)).Nonempty) :
    ∃ X Y : Set Plane, X ∈ diskChords W A ∧ Y ∈ diskChords W A ∧ X ≠ Y := by
  obtain ⟨i,f,hf,_,a,b,hab,heq,z,hz,hzW⟩ :=
    L.diskSegment_as_closed_parameter_interval d outer hlocal hends hW
  have hend := path_interval_component_endpoints_on_boundary f hf outer
    (hends i).1 (hends i).2 hz hab (hzW.symm.trans heq)
  have hWends (t : UnitInterval) (ht : t ∈ Icc a b) : f t ∈ W := by
    rw [heq]
    exact ⟨t,ht,rfl⟩
  have hO : U.openDisk ⊆ outer.openDisk := by
    rw [← U.interior_closedDisk_eq_openDisk,← outer.interior_closedDisk_eq_openDisk]
    exact interior_mono hinner
  have hOutside (q : Plane) (hqW : q ∈ W) (hq : q ∈ outer.boundary) :
      q ∉ U.closedDisk := by
    intro hu
    rw [outer.boundary_eq_closed_sdiff_open] at hq
    have hB := (show q ∈ A.closedDisk ∪ B.closedDisk from hunion.symm ▸ hu).resolve_left
      (fun h => hq.2 (hAstr h))
    have hbd : q ∈ U.boundary := by
      rw [U.boundary_eq_closed_sdiff_open]
      exact ⟨hu,fun h => hq.2 (hO h)⟩
    exact disjoint_left.mp havoid hqW ⟨hbd,hB⟩
  have ha := hOutside _ (hWends a (left_mem_Icc.mpr hab)) hend.1
  have hb := hOutside _ (hWends b (right_mem_Icc.mpr hab)) hend.2
  have hlt : a < b := by
    by_contra! hn
    have he : a = b := le_antisymm hab hn
    obtain ⟨x,hx,hxA,_⟩ := hcontact
    rw [heq,← he,Icc_self,image_singleton,mem_singleton_iff] at hx
    exact ha (hx ▸ (show x ∈ U.closedDisk from hunion ▸ Or.inl hxA))
  let F := f.subpath a b
  have hF : range F = W := (f.range_subpath_of_le a b hab).trans heq.symm
  have res := adler_ear_two_components F (injective_subpath_of_lt f hf hlt)
    A B U hunion hdis ha hb (hF.symm ▸ havoid) (hF.symm ▸ hcontact)
  rw [hF,inter_comm] at res
  exact res

/-- Case A of the first-bad-level proof: when another true segment meets
the ear base and misses the exposed arc, its preceding-level chords
contradict the already established lower-level bound. -/
theorem adler_ear_hits_segment_impossible_below_first_bad
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G)
    (j o : Fin n) (hjo : j.val < o.val)
    (B U : JordanDisk)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ i, D.drawing.vertexPoint (L.path i).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle o).disk.closedDisk)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image D.drawing) (C.circle o).disk)
    (hinner : U.closedDisk ⊆ (C.circle o).disk.closedDisk)
    (hunion : (C.circle j).disk.closedDisk ∪ B.closedDisk = U.closedDisk)
    (hdis : Disjoint (C.circle j).disk.openDisk B.openDisk)
    (havoid : Disjoint W (U.boundary ∩ B.closedDisk))
    (hcontact : (W ∩ ((C.circle j).disk.closedDisk ∩ B.closedDisk)).Nonempty)
    (hprev : (diskChords W (C.circle j).disk).Subsingleton) : False := by
  obtain ⟨X,Y,hX,hY,hn⟩ := adler_ear_forces_two_actual_chords L D.drawing
    (C.circle o).disk (C.circle j).disk B U hlocal hends
    hW hinner (C.nesting j o hjo) hunion hdis havoid hcontact
  exact hn (hprev hX hY)

theorem distinct_diskSegments_disjoint {G : FiniteMultigraph}
    (L : PathLinkage G) (d : LocalDrawing G) (D : JordanDisk) {P W : Set Plane}
    (hP : P ∈ diskSegments (L.image d) D)
    (hW : W ∈ diskSegments (L.image d) D) (hne : P ≠ W) :
    Disjoint P W := by
  obtain ⟨p,_,rfl⟩ := hP
  obtain ⟨w,_,rfl⟩ := hW
  apply disjoint_left.mpr
  intro x hp hw
  exact hne ((connectedComponentIn_eq hp).trans (connectedComponentIn_eq hw).symm)

/-- Case A with the literal hypothesis in the paper: the ear's exposed
part is in the source segment, so a different contacting segment avoids it. -/
theorem adler_ear_hits_other_segment_impossible_below_first_bad
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G)
    (j o : Fin n) (hjo : j.val < o.val)
    (B U : JordanDisk)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ i, D.drawing.vertexPoint (L.path i).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle o).disk.closedDisk)
    {W P : Set Plane} (hW : W ∈ diskSegments (L.image D.drawing) (C.circle o).disk)
    (hP : P ∈ diskSegments (L.image D.drawing) (C.circle o).disk) (hne : P ≠ W)
    (hinner : U.closedDisk ⊆ (C.circle o).disk.closedDisk)
    (hunion : (C.circle j).disk.closedDisk ∪ B.closedDisk = U.closedDisk)
    (hdis : Disjoint (C.circle j).disk.openDisk B.openDisk)
    (hArc : U.boundary ∩ B.closedDisk ⊆ W)
    (hcontact : (P ∩ ((C.circle j).disk.closedDisk ∩ B.closedDisk)).Nonempty)
    (hprev : (diskChords P (C.circle j).disk).Subsingleton) : False :=
  adler_ear_hits_segment_impossible_below_first_bad C L j o hjo B U hlocal hends hP
    hinner hunion hdis
    ((distinct_diskSegments_disjoint L D.drawing (C.circle o).disk hP hW hne).mono_right hArc)
    hcontact hprev

#print axioms distinct_diskSegments_disjoint
#print axioms adler_ear_hits_other_segment_impossible_below_first_bad
#print axioms adler_ear_hits_segment_impossible_below_first_bad
#print axioms adler_ear_forces_two_actual_chords
end Q23.Repair
