import RepairLinkageChordShapeInterval
import RepairConvexPerChordContact

open Set
namespace Q23.Repair

/-- The exact remaining cheapness step: if the trimmed base of a bounded
semicord ear were unoccupied, the semicord could be replaced by that base
arc at lower off-circle cost. The conclusion requires a true linkage
point other than the two semicord endpoints. -/
def ReducedEarBaseHit {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G) : Prop :=
  ∀ (j o : Fin n), j.val < o.val →
    ∀ {W : Set Plane}, W ∈ diskSegments (L.image D.drawing) (C.circle o).disk →
    ∀ {x y : Plane} (f : Path x y), Function.Injective f → range f = W →
      ∀ (g : LinkageInternalSemichord (C.circle j).disk f)
        (R : JordanExteriorEar (C.circle j).disk g.traceClosed (f g.source) (f g.target)),
        (L.image D.drawing ∩ (R.baseArc \ {f g.source,f g.target})).Nonempty

/-- Reduced drawing: no physical linkage edge is on a circle, so all
contacts are among the finite original vertices. -/
theorem reduced_linkage_boundary_contacts_finite {G : FiniteMultigraph}
    {d : LocalDrawing G} (L : PathLinkage G) (C : EmbeddedJordanCycle d)
    (hred : ∀ i, Disjoint (L.path i).edgeSet C.cycle.edgeSet) :
    (L.image d ∩ C.disk.boundary).Finite := by
  letI : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
  apply (Set.finite_range d.vertexPoint).subset
  rintro z ⟨hz,hzC⟩
  obtain ⟨i,hz⟩ := mem_iUnion.mp hz
  rw [← C.image_eq_boundary] at hzC
  have hz' : z ∈ d.pathImage (L.path i) ∩ d.cycleImage C.cycle := ⟨hz,hzC⟩
  rw [drawing_path_cycle_inter_of_edge_disjoint d (L.path i) C.cycle (hred i)] at hz'
  obtain ⟨v,_,he⟩ := hz'
  exact ⟨v,he⟩

/-- Every indexed internal exterior semicord would yield an actual lower
chord violation, via the minimal ear and Case A or B. Once the exact cheap
base-hit clause is supplied, none exist. -/
theorem adler_no_internal_semichords_of_base_hit
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G)
    (j o : Fin n) (hjo : j.val < o.val)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ i, D.drawing.vertexPoint (L.path i).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle o).disk.closedDisk)
    (hred : ∀ i, Disjoint (L.path i).edgeSet (C.circle j).cycle.edgeSet)
    (hhit : ReducedEarBaseHit C L)
    (hprev : ∀ W ∈ diskSegments (L.image D.drawing) (C.circle o).disk,
      (diskChords W (C.circle j).disk).Subsingleton)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image D.drawing) (C.circle o).disk)
    {x y : Plane} (f : Path x y) (hf : Function.Injective f) (hRange : range f = W)
    (hx : x ∈ (C.circle o).disk.boundary) (hy : y ∈ (C.circle o).disk.boundary) :
    IsEmpty (LinkageInternalSemichord (C.circle j).disk f) := by
  let A := (C.circle j).disk
  let O := (C.circle o).disk
  have hWsub : W ⊆ L.image D.drawing ∩ O.closedDisk := by
    obtain ⟨v,_,rfl⟩ := hW
    exact connectedComponentIn_subset _ _
  have hFA : (range f ∩ A.boundary).Finite := by
    rw [hRange]
    exact (reduced_linkage_boundary_contacts_finite L (C.circle j) hred).subset
      (inter_subset_inter_left _ (hWsub.trans inter_subset_left))
  refine ⟨fun g₀ => ?_⟩
  obtain ⟨g,R,hR⟩ := exists_minimal_indexed_semichord_ear A f hf hFA ⟨g₀⟩
  have hYsubW : g.traceClosed ⊆ W := by
    rintro _ ⟨t,ht,rfl⟩
    rw [← hRange]
    exact ⟨t,rfl⟩
  have hAs : A.closedDisk ⊆ O.openDisk := C.nesting j o hjo
  have hOc : O.openDisk ⊆ O.closedDisk := by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩
  have hU : R.glued.closedDisk ⊆ O.closedDisk := R.glued_subset_of_trace_subset O
    (hAs.trans hOc) (hYsubW.trans (hWsub.trans inter_subset_right))
  obtain ⟨z,hzL,hzA,hzNot⟩ := hhit j o hjo hW f hf hRange g R
  have hzAB : z ∈ A.closedDisk ∩ R.ear.closedDisk := R.closed_inter ▸ hzA
  have hzO : z ∈ O.closedDisk := hOc (hAs hzAB.1)
  let P := connectedComponentIn (L.image D.drawing ∩ O.closedDisk) z
  have hzP : z ∈ P := mem_connectedComponentIn ⟨hzL,hzO⟩
  have hP : P ∈ diskSegments (L.image D.drawing) O := ⟨z,⟨hzL,hzO⟩,rfl⟩
  by_cases hPW : P = W
  · have hzW : z ∈ W := hPW ▸ hzP
    rw [← hRange] at hzW
    obtain ⟨q,rfl⟩ := hzW
    have hqY : f q ∉ g.traceClosed := by
      intro hh
      exact g.traceClosed_sdiff_endpoints_exterior ⟨hh,hzNot⟩ hzAB.1
    have hqU : f q ∈ R.glued.openDisk := by
      by_contra hn
      have hh : f q ∈ R.glued.boundary := by
        rw [R.glued.boundary_eq_closed_sdiff_open]
        exact ⟨R.closed_union ▸ Or.inl hzAB.1,hn⟩
      exact hqY (R.exposed ▸ ⟨hh,hzAB.2⟩)
    have hEndsAB (t : Plane) (ht : t ∈ O.boundary) (htY : t ∉ g.traceClosed) :
        t ∉ R.ear.closedDisk := by
      intro htB
      have htU : t ∈ R.glued.closedDisk := R.closed_union ▸ Or.inr htB
      have ho : t ∉ R.glued.openDisk := by
        have hmon : R.glued.openDisk ⊆ O.openDisk := by
          rw [← R.glued.interior_closedDisk_eq_openDisk,← O.interior_closedDisk_eq_openDisk]
          exact interior_mono hU
        rw [O.boundary_eq_closed_sdiff_open] at ht
        exact fun hi => ht.2 (hmon hi)
      have hbd : t ∈ R.glued.boundary := by
        rw [R.glued.boundary_eq_closed_sdiff_open]
        exact ⟨htU,ho⟩
      exact htY (R.exposed ▸ ⟨hbd,htB⟩)
    have hs : f g.source ∈ A.closedDisk := by
      have h := g.source_mem
      rw [A.boundary_eq_closed_sdiff_open] at h
      exact h.1
    have ht : f g.target ∈ A.closedDisk := by
      have h := g.target_mem
      rw [A.boundary_eq_closed_sdiff_open] at h
      exact h.1
    have hxY : x ∉ g.traceClosed := by
      rintro ⟨u,hu,he⟩
      have hu' : u = 0 := hf (he.trans f.source.symm)
      have hs0 : g.source = 0 := le_antisymm (hu' ▸ hu.1) g.source.property.1
      have hxo : x ∈ O.openDisk := hAs (f.source ▸ (hs0 ▸ hs))
      rw [O.boundary_eq_closed_sdiff_open] at hx
      exact hx.2 hxo
    have hyY : y ∉ g.traceClosed := by
      rintro ⟨u,hu,he⟩
      have hu' : u = 1 := hf (he.trans f.target.symm)
      have ht1 : g.target = 1 := le_antisymm g.target.property.2 (hu' ▸ hu.2)
      have hyo : y ∈ O.openDisk := hAs (f.target ▸ (ht1 ▸ ht))
      rw [O.boundary_eq_closed_sdiff_open] at hy
      exact hy.2 hyo
    exact (adler_caseB_not_subsingleton_of_internal_semichords f hf A R.ear R.glued
      R.closed_union R.open_disjoint hRange hFA g.source_lt_target.le hqU
      hzAB.1 hzAB.2 hs ht R.exposed (hEndsAB _ hx hxY) (hEndsAB _ hy hyY) hR) (hprev W hW)
  · exact adler_ear_hits_other_segment_impossible_below_first_bad C L j o hjo R.ear R.glued
      hlocal hends hW hP hPW hU R.closed_union R.open_disjoint
      (R.exposed.symm ▸ hYsubW) ⟨z,hzP,hzAB⟩ (hprev P hP)

#print axioms reduced_linkage_boundary_contacts_finite
#print axioms adler_no_internal_semichords_of_base_hit
end Q23.Repair
