import RepairGraphCrosscutSide

open Set
namespace Q23.Repair

private theorem open_subset_closed_perChord (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rintro _ ⟨z,_,rfl⟩
  exact ⟨z,rfl⟩

private theorem boundary_subset_closed_perChord (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
  rw [D.boundary_eq_closed_sdiff_open]
  exact sdiff_subset

/-- The interior of a nontrivial simple drawn path is connected: it is
exactly the image of the open interval of its simple arc parameterization. -/
theorem LocalDrawing.isPreconnected_pathInterior {G : FiniteMultigraph} (d : LocalDrawing G)
    (p : GraphPath G) (hp : 0 < p.length) (hl : p.edgeSet ⊆ d.localEdges) :
    IsPreconnected (d.pathInterior p) := by
  obtain ⟨f,hf,hfr⟩ := d.drawn_path_arc p hp hl
  have hr : d.pathInterior p = f '' Ioo (0 : UnitInterval) 1 := by
    ext z
    constructor
    · rintro ⟨hz,hne⟩
      rw [← hfr] at hz
      obtain ⟨t,rfl⟩ := hz
      refine ⟨t,⟨?_,?_⟩,rfl⟩
      · exact lt_of_le_of_ne t.property.1 (fun h => hne (Or.inl (by rw [← h]; exact f.source)))
      · exact lt_of_le_of_ne t.property.2 (fun h => hne (Or.inr (by rw [h]; exact f.target)))
    · rintro ⟨t,ht,rfl⟩
      refine ⟨hfr ▸ ⟨t,rfl⟩,?_⟩
      rintro (h|h)
      · have : t = 0 := hf (h.trans f.source.symm)
        exact ht.1.ne this.symm
      · have : t = 1 := hf (h.trans f.target.symm)
        exact ht.2.ne this
  rw [hr]
  exact isPreconnected_Ioo.image f f.continuous.continuousOn

/-- Every open chord component contains the strict interior of an actual
proper original-graph chord. The chosen inner point witnesses that it lies
in the specified component, not merely somewhere on the same linkage segment. -/
theorem diskChord_has_proper_chord {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (i outer : Fin n) (hio : i.val ≤ outer.val)
    (hends : ∀ a, D.drawing.vertexPoint (L.path a).start ∉ (C.circle outer).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle outer).disk.closedDisk)
    {W X : Set Plane} (hW : W ∈ diskSegments (L.image D.drawing) (C.circle outer).disk)
    (hX : X ∈ diskChords W (C.circle i).disk) :
    ∃ p : GraphPath G, 0 < p.length ∧ p.start ≠ p.finish ∧
      p.edgeSet ⊆ D.drawing.localEdges ∧ p.start ∈ (C.circle i).cycle.vertexSet ∧
      p.finish ∈ (C.circle i).cycle.vertexSet ∧
      D.drawing.pathInterior p ⊆ (C.circle i).disk.openDisk ∧
      D.drawing.pathImage p ⊆ W ∧ D.drawing.pathInterior p ⊆ X := by
  obtain ⟨x,hx,rfl⟩ := hX
  obtain ⟨a,ha,rfl⟩ := hW
  obtain ⟨k,hk⟩ := mem_iUnion.mp (connectedComponentIn_subset _ a hx.1).1
  let J := C.circle i
  let K := C.circle outer
  let q := L.path k
  have hC : J.disk.closedDisk ⊆ K.disk.closedDisk := by
    rcases lt_or_eq_of_le hio with h|h
    · exact (C.nesting i outer h).trans (open_subset_closed_perChord K.disk)
    · change (C.circle i).disk.closedDisk ⊆ (C.circle outer).disk.closedDisk
      rw [show i = outer from Fin.ext h]
  have hs : D.drawing.vertexPoint q.start ∉ J.disk.closedDisk := fun h => (hends k).1 (hC h)
  have hf : D.drawing.vertexPoint q.finish ∉ J.disk.closedDisk := fun h => (hends k).2 (hC h)
  obtain ⟨e,hei,hex⟩ := J.inner_edge_at_path_point q hlocal hf hk hx.2
  obtain ⟨p,hp,hpn,hpl,hps,hpf,hpi,hpq,hep⟩ := J.inner_subchord_of_inner_edge q (fun e _ => hlocal e) hs hf e hei
  have hb₁ := (J.mem_boundary_iff_vertex p.start).2 hps
  have hb₂ := (J.mem_boundary_iff_vertex p.finish).2 hpf
  have hpD : D.drawing.pathImage p ⊆ J.disk.closedDisk := by
    intro z hz
    by_cases h : z ∈ ({D.drawing.vertexPoint p.start,D.drawing.vertexPoint p.finish} : Set Plane)
    · apply boundary_subset_closed_perChord J.disk
      rcases h with h|h
      · exact (show z = D.drawing.vertexPoint p.start from h) ▸ hb₁
      · exact (show z = D.drawing.vertexPoint p.finish from h) ▸ hb₂
    · exact open_subset_closed_perChord J.disk (hpi ⟨hz,h⟩)
  obtain ⟨f,_,hfp⟩ := D.drawing.drawn_path_arc p hp hpl
  have hconn : IsPreconnected (D.drawing.pathImage p) := by
    rw [← hfp]
    exact isPreconnected_range f.continuous
  have hxP : x ∈ D.drawing.pathImage p :=
    Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hep,hex⟩⟩)
  have hsubset : D.drawing.pathImage p ⊆ L.image D.drawing ∩ K.disk.closedDisk :=
    fun _ h => ⟨mem_iUnion.mpr ⟨k,hpq h⟩,hC (hpD h)⟩
  have hW' : D.drawing.pathImage p ⊆ connectedComponentIn
      (L.image D.drawing ∩ K.disk.closedDisk) a := by
    rw [connectedComponentIn_eq hx.1]
    exact hconn.subset_connectedComponentIn hxP hsubset
  have hxI : x ∈ D.drawing.pathInterior p := by
    refine ⟨hxP,?_⟩
    rw [J.disk.boundary_eq_closed_sdiff_open] at hb₁ hb₂
    rintro (h|h)
    · exact hb₁.2 ((show x = D.drawing.vertexPoint p.start from h) ▸ hx.2)
    · exact hb₂.2 ((show x = D.drawing.vertexPoint p.finish from h) ▸ hx.2)
  refine ⟨p,hp,hpn,hpl,hps,hpf,hpi,hW',?_⟩
  exact (D.drawing.isPreconnected_pathInterior p hp hpl).subset_connectedComponentIn hxI
    (fun _ hz => ⟨hW' hz.1,hpi hz⟩)

/-- The local version of Adler §3.2(ii.b): the very same positive chord
component hits the immediately preceding circle, not just its ambient segment. -/
theorem convex_per_chord_preceding_contact {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G) (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges) (outer i j : Fin n)
    (hio : i.val ≤ outer.val) (hji : j.val+1 = i.val)
    (hends : ∀ a, D.drawing.vertexPoint (L.path a).start ∉ (C.circle outer).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle outer).disk.closedDisk)
    {W X : Set Plane} (hW : W ∈ diskSegments (L.image D.drawing) (C.circle outer).disk)
    (hX : X ∈ diskChords W (C.circle i).disk) :
    (X ∩ (C.circle j).disk.boundary).Nonempty := by
  obtain ⟨p,hp,hne,hl,hs,hf,hpi,_,hpX⟩ :=
    diskChord_has_proper_chord C L hlocal i outer hio hends hW hX
  let J := C.circle i
  let K := C.circle j
  have hK : K.disk.closedDisk ⊆ J.disk.openDisk := C.nesting j i (by omega)
  have hbs := (J.mem_boundary_iff_vertex p.start).2 hs
  have hbf := (J.mem_boundary_iff_vertex p.finish).2 hf
  rw [J.disk.boundary_eq_closed_sdiff_open] at hbs hbf
  have hnotS : D.drawing.vertexPoint p.start ∉ K.disk.closedDisk := fun h => hbs.2 (hK h)
  have hnotF : D.drawing.vertexPoint p.finish ∉ K.disk.closedDisk := fun h => hbf.2 (hK h)
  by_contra hn
  have hd : Disjoint (D.drawing.pathImage p) K.disk.boundary := by
    apply disjoint_left.mpr
    intro z hz hb
    have hk := boundary_subset_closed_perChord K.disk hb
    apply hn
    refine ⟨z,hpX ⟨hz,?_⟩,hb⟩
    rintro (h|h)
    · exact hnotS ((show z = D.drawing.vertexPoint p.start from h) ▸ hk)
    · exact hnotF ((show z = D.drawing.vertexPoint p.finish from h) ▸ hk)
  obtain ⟨f,_,hfp⟩ := D.drawing.drawn_path_arc p hp hl
  have hz : D.drawing.vertexPoint p.start ∈ D.drawing.pathImage p := by
    rw [← hfp]
    exact ⟨0,f.source⟩
  have hconn : IsPreconnected (D.drawing.pathImage p) := by
    rw [← hfp]
    exact isPreconnected_range f.continuous
  have hdis : Disjoint (D.drawing.pathImage p) K.disk.closedDisk :=
    disjoint_left.mpr (fun _ h =>
      K.disk.connected_avoids_boundary_outside _ hconn hd ⟨_,hz,hnotS⟩ h)
  obtain ⟨S,A,B,ha,hb⟩ := graph_chord_sides_realized J p hp hne hl hs hf hpi
  have stop (E : EmbeddedJordanCycle D.drawing)
      (h₁ : K.disk.closedDisk ⊂ E.disk.closedDisk)
      (h₂ : E.disk.closedDisk ⊂ J.disk.closedDisk)
      (h₃ : Disjoint E.disk.boundary K.disk.closedDisk) : False := by
    refine htight.2 j i hji.symm E ?_ h₁ h₂
    rw [E.image_eq_boundary]
    exact fun _ hb => ⟨h₂.le (boundary_subset_closed_perChord E.disk hb),disjoint_left.mp h₃ hb⟩
  rcases S.strictly_intermediate hK hdis ⟨_,hz⟩ with hA|hB
  · rw [← ha] at hA
    exact stop A hA.1 hA.2.1 hA.2.2
  · rw [← hb] at hB
    exact stop B hB.1 hB.2.1 hB.2.2

#print axioms LocalDrawing.isPreconnected_pathInterior
#print axioms diskChord_has_proper_chord
#print axioms convex_per_chord_preceding_contact
end Q23.Repair
