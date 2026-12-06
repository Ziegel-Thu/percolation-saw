import RepairAnnularContactPrefixes

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph} {n : ℕ} {D : LocalAnnulusEmbedding G}
variable {R : WeakRailedAnnulus D (2*n+2) (2*n+2)} (H : AnnularPointContact R)

private theorem edges_endpoints {P : GraphPath G} {e : G.Edge} (h : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := h
  rcases P.incidence i with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨⟨i.castSucc,h1.symm⟩,⟨i.succ,h2.symm⟩⟩
  · exact ⟨⟨i.succ,h1.symm⟩,⟨i.castSucc,h2.symm⟩⟩

private theorem drawn_disjoint {d : LocalDrawing G} {P Q : GraphPath G}
    (h : Disjoint P.vertexSet Q.vertexSet) : Disjoint (d.pathImage P) (d.pathImage Q) := by
  have he : Disjoint P.edgeSet Q.edgeSet := Set.disjoint_left.mpr fun e he hf =>
    Set.disjoint_left.mp h (edges_endpoints he).1 (edges_endpoints hf).1
  rw [Set.disjoint_iff_inter_eq_empty]
  change d.graphImage P.vertexSet P.edgeSet ∩ d.graphImage Q.vertexSet Q.edgeSet = ∅
  rw [drawing_graphImage_inter_of_edge_disjoint _ _ _ _ _ he
    (fun _ => edges_endpoints) (fun _ => edges_endpoints),
    Set.disjoint_iff_inter_eq_empty.mp h,Set.image_empty]

/-- A concrete non-alternating inner quartet would supply these two disjoint
short row arcs. Their two corresponding physical connectors are disjoint. -/
theorem AnnularPointContact.quartet_routes (r t u v w : Fin (2*n+2)) (hr : 0 < r.val)
    (htu : t ≠ u) (hvw : v ≠ w) (htv : t ≠ v) (htw : t ≠ w)
    (huv : u ≠ v) (huw : u ≠ w) (c b : GraphPath G)
    (hcv : c.vertexSet ⊆ (R.circle r).cycle.vertexSet)
    (hce : c.edgeSet ⊆ (R.circle r).cycle.edgeSet)
    (hbv : b.vertexSet ⊆ (R.circle r).cycle.vertexSet)
    (hbe : b.edgeSet ⊆ (R.circle r).cycle.edgeSet)
    (hcs : c.start = (H.prefix r t).path.finish) (hct : c.finish = (H.prefix r u).path.finish)
    (hbs : b.start = (H.prefix r v).path.finish) (hbt : b.finish = (H.prefix r w).path.finish)
    (hc_b : Disjoint c.vertexSet b.vertexSet)
    (hc_v : (H.prefix r v).path.finish ∉ c.vertexSet)
    (hc_w : (H.prefix r w).path.finish ∉ c.vertexSet)
    (hb_t : (H.prefix r t).path.finish ∉ b.vertexSet)
    (hb_u : (H.prefix r u).path.finish ∉ b.vertexSet) :
    ∃ p q : GraphPath G, p.start = (R.rail t).start ∧ p.finish = (R.rail u).start ∧
      q.start = (R.rail v).start ∧ q.finish = (R.rail w).start ∧
      0 < p.length ∧ 0 < q.length ∧ p.edgeSet ⊆ D.drawing.localEdges ∧
      q.edgeSet ⊆ D.drawing.localEdges ∧ D.drawing.pathInterior p ⊆ D.outer.openDisk ∧
      D.drawing.pathImage q ⊆ D.outer.closedDisk ∧
      Disjoint (D.drawing.pathImage p) (D.drawing.pathImage q) := by
  obtain ⟨p,hps,hpt,_,hpv,_,hpl,hpe,_,hpi⟩ := H.prefix_crosscut r t u hr htu c hcv hce hcs hct
  obtain ⟨q,hqs,hqt,_,hqv,_,hql,hqe,hqc,_⟩ := H.prefix_crosscut r v w hr hvw b hbv hbe hbs hbt
  have miss (k : Fin (2*n+2)) (A : GraphPath G) (hA : A.vertexSet ⊆ (R.circle r).cycle.vertexSet)
      (h : (H.prefix r k).path.finish ∉ A.vertexSet) :
      Disjoint (H.prefix r k).path.vertexSet A.vertexSet := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have he : z ∈ (H.prefix r k).path.vertexSet ∩ (R.circle r).cycle.vertexSet := ⟨hz,hA hz'⟩
    rw [H.prefix_vertex_inner r k,Set.mem_singleton_iff] at he
    exact h (he ▸ hz')
  have hd : Disjoint p.vertexSet q.vertexSet := by
    rw [hpv,hqv]
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
    · exact Set.disjoint_left.mp (H.prefixes_disjoint r t v htv) hx hy
    · exact Set.disjoint_left.mp (miss t b hbv hb_t) hx hy
    · exact Set.disjoint_left.mp (H.prefixes_disjoint r t w htw) hx hy
    · exact Set.disjoint_left.mp (miss v c hcv hc_v) hy hx
    · exact Set.disjoint_left.mp hc_b hx hy
    · exact Set.disjoint_left.mp (miss w c hcv hc_w) hy hx
    · exact Set.disjoint_left.mp (H.prefixes_disjoint r u v huv) hx hy
    · exact Set.disjoint_left.mp (miss u b hbv hb_u) hx hy
    · exact Set.disjoint_left.mp (H.prefixes_disjoint r u w huw) hx hy
  exact ⟨p,q,hps,hpt,hqs,hqt,hpl,hql,hpe,hqe,hpi,hqc,drawn_disjoint hd⟩

#print axioms AnnularPointContact.quartet_routes

end Q23.Repair
