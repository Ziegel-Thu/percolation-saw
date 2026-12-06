import RepairConvexLinkageNoZero
import RepairSchoenfliesClosedCrosscut

open Set
namespace Q23.Repair

private theorem JordanDisk.open_subset_closed_aux (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

private theorem JordanDisk.boundary_subset_closed_aux (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
  rw [D.boundary_eq_closed_sdiff_open]
  exact sdiff_subset

/-- A component containing an actual inner point contains its entire
proper chord, including both boundary ends. -/
theorem segment_has_proper_chord {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (i outer : Fin n) (hio : i.val ≤ outer.val)
    (hends : ∀ a, D.drawing.vertexPoint (L.path a).start ∉ (C.circle outer).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle outer).disk.closedDisk)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image D.drawing) (C.circle outer).disk)
    (hx : (W ∩ (C.circle i).disk.openDisk).Nonempty) :
    ∃ p : GraphPath G, 0 < p.length ∧ p.start ≠ p.finish ∧
      p.edgeSet ⊆ D.drawing.localEdges ∧ p.start ∈ (C.circle i).cycle.vertexSet ∧
      p.finish ∈ (C.circle i).cycle.vertexSet ∧
      D.drawing.pathInterior p ⊆ (C.circle i).disk.openDisk ∧ D.drawing.pathImage p ⊆ W := by
  obtain ⟨a,ha,rfl⟩ := hW
  obtain ⟨x,hW,hx⟩ := hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (connectedComponentIn_subset _ a hW).1
  let J := C.circle i
  let K := C.circle outer
  let q := L.path k
  have hC : J.disk.closedDisk ⊆ K.disk.closedDisk := by
    rcases lt_or_eq_of_le hio with h|h
    · exact (C.nesting i outer h).trans K.disk.open_subset_closed_aux
    · change (C.circle i).disk.closedDisk ⊆ (C.circle outer).disk.closedDisk
      rw [show i = outer from Fin.ext h]
  have hs : D.drawing.vertexPoint q.start ∉ J.disk.closedDisk := fun h => (hends k).1 (hC h)
  have hf : D.drawing.vertexPoint q.finish ∉ J.disk.closedDisk := fun h => (hends k).2 (hC h)
  obtain ⟨e,hei,hex⟩ := J.inner_edge_at_path_point q hlocal hf hk hx
  obtain ⟨p,hp,hpn,hpl,hps,hpf,hpi,hpq,hep⟩ := J.inner_subchord_of_inner_edge q (fun e _ => hlocal e) hs hf e hei
  refine ⟨p,hp,hpn,hpl,hps,hpf,hpi,?_⟩
  have hpD : D.drawing.pathImage p ⊆ J.disk.closedDisk := by
    intro z hz
    by_cases h : z ∈ ({D.drawing.vertexPoint p.start,D.drawing.vertexPoint p.finish} : Set Plane)
    · apply J.disk.boundary_subset_closed_aux
      rcases h with h|h
      · have hh : z = D.drawing.vertexPoint p.start := h
        exact hh ▸ (J.mem_boundary_iff_vertex _).2 hps
      · have hh : z = D.drawing.vertexPoint p.finish := h
        exact hh ▸ (J.mem_boundary_iff_vertex _).2 hpf
    · exact J.disk.open_subset_closed_aux (hpi ⟨hz,h⟩)
  obtain ⟨f,_,hfp⟩ := D.drawing.drawn_path_arc p hp hpl
  have hconn : IsPreconnected (D.drawing.pathImage p) := by
    rw [← hfp]
    exact isPreconnected_range f.continuous
  have hxP : x ∈ D.drawing.pathImage p :=
    Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hep,hex⟩⟩)
  have hsubset : D.drawing.pathImage p ⊆ L.image D.drawing ∩ K.disk.closedDisk :=
    fun _ h => ⟨mem_iUnion.mpr ⟨k,hpq h⟩,hC (hpD h)⟩
  have hsame := connectedComponentIn_eq hW
  rw [hsame]
  exact hconn.subset_connectedComponentIn hxP hsubset

/-- Pure crosscut geometry, isolated from the graph-cycle realization:
one true side is strictly intermediate if the crosscut avoids the
inner closed disk. -/
theorem ClosedDiskCrosscutSides.strictly_intermediate
    {J K : JordanDisk} {P : Set Plane} (S : ClosedDiskCrosscutSides J P)
    (hK : K.closedDisk ⊆ J.openDisk) (hp : Disjoint P K.closedDisk) (hP : P.Nonempty) :
    (K.closedDisk ⊂ S.first.closedDisk ∧ S.first.closedDisk ⊂ J.closedDisk ∧
      Disjoint S.first.boundary K.closedDisk) ∨
    (K.closedDisk ⊂ S.second.closedDisk ∧ S.second.closedDisk ⊂ J.closedDisk ∧
      Disjoint S.second.boundary K.closedDisk) := by
  have hc : K.openDisk ⊆ J.closedDisk \ P := fun _ h =>
    ⟨J.open_subset_closed_aux (hK (K.open_subset_closed_aux h)),
    fun hp' => Set.disjoint_left.mp hp hp' (K.open_subset_closed_aux h)⟩
  have hb : Disjoint J.boundary K.closedDisk := by
    apply Set.disjoint_left.mpr
    intro x hx hk
    rw [J.boundary_eq_closed_sdiff_open] at hx
    exact hx.2 (hK hk)
  have both (A B : JordanDisk) (Arc : Set Plane) (hun : A.closedDisk ∪ B.closedDisk = J.closedDisk)
      (hinter : A.closedDisk ∩ B.closedDisk = P) (hbound : A.boundary = Arc ∪ P)
      (hArc : Arc ⊆ J.boundary) (hA : K.openDisk ⊆ A.closedDisk \ P)
      (hB : B.openDisk ⊆ B.closedDisk \ P) :
      K.closedDisk ⊂ A.closedDisk ∧ A.closedDisk ⊂ J.closedDisk ∧
        Disjoint A.boundary K.closedDisk := by
    have hbA : Disjoint A.boundary K.closedDisk := by
      rw [hbound,disjoint_union_left]
      exact ⟨hb.mono_left hArc,hp⟩
    have hKA : K.closedDisk ⊆ A.closedDisk := by
      rw [← K.closure_openDisk]
      exact closure_minimal (hA.trans sdiff_subset) A.closedDisk_isClosed
    have hAJ : A.closedDisk ⊆ J.closedDisk := hun ▸ subset_union_left
    have hKA' : K.closedDisk ≠ A.closedDisk := by
      have hboundP : P ⊆ A.boundary := hbound ▸ subset_union_right
      obtain ⟨z,hz⟩ := hP
      intro he
      have hzA := hboundP hz
      exact Set.disjoint_left.mp hbA hzA (he.symm ▸ A.boundary_subset_closed_aux hzA)
    have hAJ' : A.closedDisk ≠ J.closedDisk := by
      intro he
      obtain ⟨z,hz⟩ := B.openDisk_isConnected.nonempty
      have hzJ : z ∈ J.closedDisk := hun ▸ Or.inr (hB hz).1
      exact (hB hz).2 (hinter ▸ ⟨he ▸ hzJ,(hB hz).1⟩)
    exact ⟨ssubset_iff_subset_ne.mpr ⟨hKA,hKA'⟩,ssubset_iff_subset_ne.mpr ⟨hAJ,hAJ'⟩,hbA⟩
  rcases S.awaySide_eq_either K.openDisk_isConnected hc with ⟨hF,_⟩|⟨hS,_⟩
  · exact Or.inl (both _ _ _ S.closed_union S.closed_inter S.first_boundary
      (S.boundary_union ▸ subset_union_left) hF (S.second_open_subset J P))
  · exact Or.inr (both _ _ _ ((union_comm _ _).trans S.closed_union)
      ((inter_comm _ _).trans S.closed_inter) S.second_boundary
      (S.boundary_union ▸ subset_union_right) hS (S.first_open_subset J P))

/-- Both sides of an actual graph chord, realized by original graph edges.
The interface includes equality of the actual closed disks and does not
postulate any new vertices or edges. -/
def GraphChordSidesRealized : Prop :=
  ∀ {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) (p : GraphPath G),
    0 < p.length → p.start ≠ p.finish → p.edgeSet ⊆ d.localEdges →
    p.start ∈ J.cycle.vertexSet → p.finish ∈ J.cycle.vertexSet →
    d.pathInterior p ⊆ J.disk.openDisk →
    ∃ S : ClosedDiskCrosscutSides J.disk (d.pathImage p),
      ∃ A B : EmbeddedJordanCycle d,
        A.disk = S.first ∧ B.disk = S.second

/-- Exact preceding-contact clause of the unchanged convex-linkage theorem,
once the two geometric sides are realized by genuine graph cycles. -/
theorem convex_preceding_contact_of_graph_sides (hreal : GraphChordSidesRealized)
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G) (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ o : Fin n, o.val + 1 = n → ∀ a,
      D.drawing.vertexPoint (L.path a).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path a).finish ∉ (C.circle o).disk.closedDisk) :
    ConvexPrecedingContact C L := by
  intro o ho W hW i hi X hX j hj
  obtain ⟨x,hx,_⟩ := hX
  have hio : i.val ≤ o.val := by have := i.isLt; omega
  obtain ⟨p,hp,hne,hl,hs,hf,hpi,hpw⟩ :=
    segment_has_proper_chord C L hlocal i o hio (hends o ho) hW ⟨x,hx⟩
  let J := C.circle i
  let K := C.circle j
  by_contra hn
  have hd : Disjoint (D.drawing.pathImage p) K.disk.boundary := by
    apply disjoint_left.mpr
    exact fun _ h hb => hn ⟨_,hpw h,hb⟩
  have hK : K.disk.closedDisk ⊆ J.disk.openDisk := C.nesting j i (by omega)
  have hbs : D.drawing.vertexPoint p.start ∈ J.disk.boundary :=
    (J.mem_boundary_iff_vertex _).mpr hs
  have hnot : D.drawing.vertexPoint p.start ∉ K.disk.closedDisk := by
    rw [J.disk.boundary_eq_closed_sdiff_open] at hbs
    exact fun h => hbs.2 (hK h)
  obtain ⟨f,_,hfp⟩ := D.drawing.drawn_path_arc p hp hl
  have hP : (D.drawing.pathImage p).Nonempty := by
    rw [← hfp]
    exact ⟨f 0,0,rfl⟩
  have hz : D.drawing.vertexPoint p.start ∈ D.drawing.pathImage p := by
    rw [← hfp]
    exact ⟨0,f.source⟩
  have hconn : IsPreconnected (D.drawing.pathImage p) := by
    rw [← hfp]
    exact isPreconnected_range f.continuous
  have hdis : Disjoint (D.drawing.pathImage p) K.disk.closedDisk :=
    disjoint_left.mpr (fun _ h =>
      K.disk.connected_avoids_boundary_outside _ hconn hd ⟨_,hz,hnot⟩ h)
  obtain ⟨S,A,B,ha,hb⟩ := hreal J p hp hne hl hs hf hpi
  have stop (E : EmbeddedJordanCycle D.drawing)
      (h₁ : K.disk.closedDisk ⊂ E.disk.closedDisk)
      (h₂ : E.disk.closedDisk ⊂ J.disk.closedDisk)
      (h₃ : Disjoint E.disk.boundary K.disk.closedDisk) : False := by
    refine htight.2 j i hj.symm E ?_ h₁ h₂
    rw [E.image_eq_boundary]
    exact fun _ hb => ⟨h₂.le (E.disk.boundary_subset_closed_aux hb),disjoint_left.mp h₃ hb⟩
  rcases S.strictly_intermediate hK hdis hP with hA|hB
  · rw [← ha] at hA
    exact stop A hA.1 hA.2.1 hA.2.2
  · rw [← hb] at hB
    exact stop B hB.1 hB.2.1 hB.2.2

#print axioms convex_preceding_contact_of_graph_sides
#print axioms segment_has_proper_chord
#print axioms ClosedDiskCrosscutSides.strictly_intermediate
end Q23.Repair
