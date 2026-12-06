import RepairAnnularPointContact
import RepairStripBoundaryOrder
import RepairPathOps

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph}

/-- Two actual disjoint drawn graph routes cannot realize interlaced
contacts on a Jordan boundary. No global drawing of the ambient graph is
needed. The two boundary pieces are the components of the circle after
removing the endpoints of the first route. -/
theorem LocalDrawing.annular_quartet_crossing (d : LocalDrawing G)
    (D : JordanDisk) (p : GraphPath G) (X U V : Set Plane)
    (pos : 0 < p.length) (loc : p.edgeSet ⊆ d.localEdges)
    (hs : d.vertexPoint p.start ∈ D.boundary) (ht : d.vertexPoint p.finish ∈ D.boundary)
    (hi : d.pathInterior p ⊆ D.openDisk)
    (cover : D.boundary ⊆ (U ∪ V) ∪ d.pathImage p)
    (hu : U ⊆ D.boundary) (hv : V ⊆ D.boundary)
    (connU : IsPreconnected U) (connV : IsPreconnected V)
    (avoidU : Disjoint U (d.pathImage p)) (avoidV : Disjoint V (d.pathImage p))
    (hX : X ⊆ D.closedDisk) (connX : IsPreconnected X)
    (hxU : (X ∩ U).Nonempty) (hxV : (X ∩ V).Nonempty) :
    (X ∩ d.pathImage p).Nonempty := by
  obtain ⟨S⟩ := d.exists_drawn_closedCrosscutSides D p pos loc hs ht hi
  exact S.alternating_boundary_intersection cover hu hv connU connV avoidU avoidV hX connX hxU hxV

/-- Build the physical crosscut candidate along two rails and their chosen
inner circle arc. The identity of every original edge/vertex is kept. -/
theorem annular_rail_arc_rail {a c b : GraphPath G}
    (ha : a.finish = c.start) (hb : c.finish = b.finish)
    (hia : a.vertexSet ∩ c.vertexSet = {a.finish})
    (hib : c.vertexSet ∩ b.vertexSet = {b.finish})
    (hab : Disjoint a.vertexSet b.vertexSet) :
    ∃ p : GraphPath G, p.length = a.length + c.length + b.length ∧
      p.start = a.start ∧ p.finish = b.start ∧
      p.vertexSet = a.vertexSet ∪ c.vertexSet ∪ b.vertexSet ∧
      p.edgeSet = a.edgeSet ∪ c.edgeSet ∪ b.edgeSet := by
  obtain ⟨q,hql,hqs,hqt,hqv,hqe⟩ := graphPath_concat_exists a c ha hia
  obtain ⟨b',hbl,hbs,hbt,hvs,hes⟩ := graphPath_reverse_exists b
  have hj : q.finish = b'.start := hqt.trans (hb.trans hbs.symm)
  have hi : q.vertexSet ∩ b'.vertexSet = {q.finish} := by
    rw [hqv,hvs,union_inter_distrib_right,Set.disjoint_iff_inter_eq_empty.mp hab,empty_union,hib,
      hqt,hb]
  obtain ⟨p,hpl,hps,hpt,hpv,hpe⟩ := graphPath_concat_exists q b' hj hi
  exact ⟨p,by rw [hpl,hql,hbl],hps.trans hqs,hpt.trans hbt,
    by rw [hpv,hqv,hvs],by rw [hpe,hqe,hes]⟩

#print axioms LocalDrawing.annular_quartet_crossing
#print axioms annular_rail_arc_rail
end Q23.Repair
