import RepairAnnularQuotientRowsRails

open Set
namespace Q23.Repair.GridContactCollapse
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} (X : GridContactCollapse R)

def contactVertex (r : Fin a) (t : Fin s) : X.graph.Vertex :=
  X.projVertex (R.gridContact (r,t)).arc.path.start

theorem contactVertex_row {r : Fin a} (t : Fin s) (J : X.QuotientRow r) :
    X.contactVertex r t ∈ J.row.cycle.vertexSet := by
  rw [J.vertices]
  have hv : (R.gridContact (r,t)).arc.path.start ∈ (R.gridContact (r,t)).arc.path.vertexSet := ⟨0,rfl⟩
  rw [(R.gridContact (r,t)).vertices] at hv
  exact ⟨_,hv.2,rfl⟩

theorem contactVertex_rail (r : Fin a) {t : Fin s} (P : X.QuotientRail t) :
    X.contactVertex r t ∈ P.path.vertexSet := by
  rw [P.vertices]
  have hv : (R.gridContact (r,t)).arc.path.start ∈ (R.gridContact (r,t)).arc.path.vertexSet := ⟨0,rfl⟩
  rw [(R.gridContact (r,t)).vertices] at hv
  exact ⟨_,hv.1,rfl⟩

theorem contactVertex_eq {r : Fin a} {t : Fin s} {w : G.Vertex}
    (hw : w ∈ (R.gridContact (r,t)).arc.path.vertexSet) :
    X.projVertex w = X.contactVertex r t :=
  (X.projVertex_eq_iff _ _).mpr (Or.inr ⟨(r,t),hw,⟨0,rfl⟩⟩)

theorem quotient_rows_disjoint {r t : Fin a} (J : X.QuotientRow r) (K : X.QuotientRow t)
    (hne : r ≠ t) : Disjoint J.row.cycle.vertexSet K.row.cycle.vertexSet := by
  rw [J.vertices,K.vertices]
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,rfl⟩ ⟨q,hq,h⟩
  rcases (X.projVertex_eq_iff _ _).mp h.symm with he | ⟨x,hp',hq'⟩
  · exact Set.disjoint_left.mp (R.circle_vertices_disjoint r t hne) hp (he.symm ▸ hq)
  · rw [(R.gridContact x).vertices] at hp' hq'
    have hxr : x.1 = r := by
      by_contra h
      exact Set.disjoint_left.mp (R.circle_vertices_disjoint x.1 r h) hp'.2 hp
    have hxt : x.1 = t := by
      by_contra h
      exact Set.disjoint_left.mp (R.circle_vertices_disjoint x.1 t h) hq'.2 hq
    exact hne (hxr.symm.trans hxt)

theorem quotient_rails_disjoint {r t : Fin s} (J : X.QuotientRail r) (K : X.QuotientRail t)
    (hne : r ≠ t) : Disjoint J.path.vertexSet K.path.vertexSet := by
  rw [J.vertices,K.vertices]
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,rfl⟩ ⟨q,hq,h⟩
  rcases (X.projVertex_eq_iff _ _).mp h.symm with he | ⟨x,hp',hq'⟩
  · exact Set.disjoint_left.mp (R.rails_disjoint r t hne) hp (he.symm ▸ hq)
  · rw [(R.gridContact x).vertices] at hp' hq'
    have hxr : x.2 = r := by
      by_contra h
      exact Set.disjoint_left.mp (R.rails_disjoint x.2 r h) hp'.1 hp
    have hxt : x.2 = t := by
      by_contra h
      exact Set.disjoint_left.mp (R.rails_disjoint x.2 t h) hq'.1 hq
    exact hne (hxr.symm.trans hxt)

theorem quotient_contact_graph {r : Fin a} {t : Fin s} (J : X.QuotientRow r) (P : X.QuotientRail t) :
    J.row.cycle.vertexSet ∩ P.path.vertexSet = {X.contactVertex r t} := by
  ext z
  constructor
  · rintro ⟨hz,hw⟩
    rw [J.vertices] at hz
    rw [P.vertices] at hw
    obtain ⟨v,hv,rfl⟩ := hz
    obtain ⟨w,hw,he⟩ := hw
    apply Set.mem_singleton_iff.mpr
    rcases (X.projVertex_eq_iff _ _).mp he.symm with he' | ⟨x,hv',hw'⟩
    · apply X.contactVertex_eq
      rw [(R.gridContact (r,t)).vertices]
      exact ⟨he'.symm ▸ hw,hv⟩
    · have hv'' := (R.gridContact x).vertices ▸ hv'
      have hw'' := (R.gridContact x).vertices ▸ hw'
      have hr : x.1 = r := by
        by_contra hn
        exact Set.disjoint_left.mp (R.circle_vertices_disjoint x.1 r hn) hv''.2 hv
      have ht : x.2 = t := by
        by_contra hn
        exact Set.disjoint_left.mp (R.rails_disjoint x.2 t hn) hw''.1 hw
      have hx : x = (r,t) := Prod.ext hr ht
      exact X.contactVertex_eq (hx ▸ hv')
  · rintro rfl
    exact ⟨X.contactVertex_row t J,X.contactVertex_rail r P⟩

theorem quotient_contact_plane {r : Fin a} {t : Fin s} (J : X.QuotientRow r) (P : X.QuotientRail t) :
    X.drawing.cycleImage J.row.cycle ∩ X.drawing.pathImage P.path =
      {X.drawing.vertexPoint (X.contactVertex r t)} := by
  have hE : Disjoint P.path.edgeSet J.row.cycle.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e hP hJ
    have hp : X.origEdge e ∈ (R.rail t).edgeSet ∩ X.edgeSet := P.edges ▸ ⟨e,hP,rfl⟩
    have hj : X.origEdge e ∈ (R.circle r).cycle.edgeSet ∩ X.edgeSet := J.edges ▸ ⟨e,hJ,rfl⟩
    exact (X.origEdge_kept e).2.1 (r,t) ((R.gridContact (r,t)).edges.symm ▸ ⟨hp.1,hj.1⟩)
  rw [inter_comm,drawing_path_cycle_inter_of_edge_disjoint _ _ _ hE,inter_comm,
    X.quotient_contact_graph J P,Set.image_singleton]

#print axioms quotient_contact_plane
#print axioms quotient_rows_disjoint
#print axioms quotient_rails_disjoint
end
end Q23.Repair.GridContactCollapse
