import RepairAdlerSuccessorSides
import RepairConvexPerChordContact

open Set
namespace Q23.Repair

private theorem successor_graphImage_union_support {G : FiniteMultigraph} (d : LocalDrawing G)
    (p q : GraphPath G) (c : GraphCycle G)
    (hv : p.vertexSet ∪ q.vertexSet = c.vertexSet) (he : p.edgeSet ∪ q.edgeSet = c.edgeSet) :
    d.pathImage p ∪ d.pathImage q = d.cycleImage c := by
  ext z
  change (z ∈ d.graphImage p.vertexSet p.edgeSet ∨ z ∈ d.graphImage q.vertexSet q.edgeSet) ↔
    z ∈ d.graphImage c.vertexSet c.edgeSet
  rw [← hv,← he]
  simp only [LocalDrawing.graphImage,mem_union,mem_image,mem_iUnion]
  constructor
  · rintro ((⟨v,hv,rfl⟩ | ⟨e,he,hz⟩) | (⟨v,hv,rfl⟩ | ⟨e,he,hz⟩))
    · exact Or.inl ⟨v,Or.inl hv,rfl⟩
    · exact Or.inr ⟨e,⟨Or.inl he,hz⟩⟩
    · exact Or.inl ⟨v,Or.inr hv,rfl⟩
    · exact Or.inr ⟨e,⟨Or.inr he,hz⟩⟩
  · rintro (⟨v,hv | hv,hz⟩ | ⟨e,⟨he | he,hz⟩⟩)
    · exact Or.inl (Or.inl ⟨v,hv,hz⟩)
    · exact Or.inr (Or.inl ⟨v,hv,hz⟩)
    · exact Or.inl (Or.inr ⟨e,⟨he,hz⟩⟩)
    · exact Or.inr (Or.inr ⟨e,⟨he,hz⟩⟩)

/-- Choose the actual original-circle arc lying on the second side of a
proper crosscut. No arc status is assumed of the raw side record's
boundary fields: the graph provides both candidate arcs, and actual
closed-side separation selects one of them. -/
theorem ClosedDiskCrosscutSides.exists_away_graph_boundary_arc
    {G : FiniteMultigraph} {d : LocalDrawing G} (C : EmbeddedJordanCycle d)
    {P : Set Plane} (T : ClosedDiskCrosscutSides C.disk P)
    {p q : G.Vertex} (hp : p ∈ C.cycle.vertexSet) (hq : q ∈ C.cycle.vertexSet) (hne : p ≠ q)
    (hpb : P ∩ C.disk.boundary = {d.vertexPoint p,d.vertexPoint q}) :
    ∃ Q : GraphPath G, Q.start = p ∧ Q.finish = q ∧ 0 < Q.length ∧
      Q.vertexSet ⊆ C.cycle.vertexSet ∧ Q.edgeSet ⊆ C.cycle.edgeSet ∧
      d.pathImage Q ⊆ T.second.closedDisk := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  have hij : i ≠ j := fun h => hne (hi.symm.trans ((congrArg C.cycle.vertex h).trans hj))
  obtain ⟨a,b,ha,hb,has,haf,hbs,hbf,hE,hdis,hV,hVI⟩ :=
    graphCycle_arc_partition C.cycle i j hij
  rw [hi] at has hbf
  rw [hj] at haf hbs
  have haE : a.edgeSet ⊆ C.cycle.edgeSet := hE ▸ subset_union_left
  have hbE : b.edgeSet ⊆ C.cycle.edgeSet := hE ▸ subset_union_right
  have haV : a.vertexSet ⊆ C.cycle.vertexSet := hV ▸ subset_union_left
  have hbV : b.vertexSet ⊆ C.cycle.vertexSet := hV ▸ subset_union_right
  have hcov : d.pathImage a ∪ d.pathImage b = C.disk.boundary :=
    (successor_graphImage_union_support d a b C.cycle hV hE).trans C.image_eq_boundary
  have hSides (Q : GraphPath G) (hPos : 0 < Q.length) (hLocal : Q.edgeSet ⊆ d.localEdges)
      (hends : ({d.vertexPoint Q.start,d.vertexPoint Q.finish} : Set Plane) =
        {d.vertexPoint p,d.vertexPoint q})
      (hQ : d.pathImage Q ⊆ C.disk.boundary) :
      d.pathImage Q ⊆ T.first.closedDisk ∨ d.pathImage Q ⊆ T.second.closedDisk := by
    have hLeft : ({d.vertexPoint Q.start,d.vertexPoint Q.finish} : Set Plane) ⊆
        T.first.closedDisk ∩ T.second.closedDisk := by
      rw [hends,T.closed_inter,← hpb]
      exact inter_subset_left
    by_contra hn
    rw [not_or] at hn
    obtain ⟨x,hxQ,hxL⟩ := Set.not_subset.mp hn.1
    obtain ⟨y,hyQ,hyR⟩ := Set.not_subset.mp hn.2
    have hxP : x ∈ d.pathInterior Q := ⟨hxQ,fun h => hxL (hLeft h).1⟩
    have hyP : y ∈ d.pathInterior Q := ⟨hyQ,fun h => hyR (hLeft h).2⟩
    have hsub : d.pathInterior Q ⊆ T.first.closedDisk ∪ T.second.closedDisk := by
      rw [T.closed_union]
      intro z hz
      have hB := hQ hz.1
      rw [C.disk.boundary_eq_closed_sdiff_open] at hB
      exact hB.1
    have hPL := d.isPreconnected_pathInterior Q hPos hLocal
    have hyL := (hsub hyP).resolve_right hyR
    have hxR := (hsub hxP).resolve_left hxL
    obtain ⟨z,hz,hSide⟩ := isPreconnected_closed_iff.mp hPL T.first.closedDisk T.second.closedDisk
      T.first.closedDisk_isClosed T.second.closedDisk_isClosed hsub ⟨y,hyP,hyL⟩ ⟨x,hxP,hxR⟩
    rw [T.closed_inter] at hSide
    exact hz.2 (hends.symm ▸ hpb ▸ ⟨hSide,hQ hz.1⟩)
  have hA := hSides a ha (haE.trans C.edges_local) (by rw [has,haf]) (hcov ▸ subset_union_left)
  have hB := hSides b hb (hbE.trans C.edges_local) (by rw [hbs,hbf,pair_comm]) (hcov ▸ subset_union_right)
  rcases hA with hLeft | hRight
  · rcases hB with hLeft' | hRight'
    · have hBound : C.disk.boundary ⊆ T.first.closedDisk := hcov ▸ union_subset hLeft hLeft'
      have hAll := C.disk.closedDisk_subset_of_boundary_subset T.first hBound
      obtain ⟨z,hz⟩ := T.second.openDisk_isConnected.nonempty
      have hz' := T.second_open_subset C.disk P hz
      have hzOuter : z ∈ C.disk.closedDisk := T.closed_union ▸ Or.inr hz'.1
      exact False.elim (hz'.2 (T.closed_inter ▸ ⟨hAll hzOuter,hz'.1⟩))
    · obtain ⟨Q,hQl,hQs,hQf,hQv,hQe⟩ := graphPath_reverse_exists b
      have hTrace : d.pathImage Q = d.pathImage b := by unfold LocalDrawing.pathImage; rw [hQv,hQe]
      exact ⟨Q,hQs.trans hbf,hQf.trans hbs,by omega,hQv.symm ▸ hbV,hQe.symm ▸ hbE,hTrace.symm ▸ hRight'⟩
  · exact ⟨a,has,haf,ha,haV,haE,hRight⟩

#print axioms ClosedDiskCrosscutSides.exists_away_graph_boundary_arc
end Q23.Repair
