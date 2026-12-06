import RepairAnnularActualOrder
import RepairAnnularGridContactCollapse

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph} {a s : ℕ} {D : LocalAnnulusEmbedding G}
variable (R : RailedAnnulus D a s)

private theorem graphImage_mono_annular (d : LocalDrawing G)
    {V W : Set G.Vertex} {E F : Set G.Edge} (hV : V ⊆ W) (hE : E ⊆ F) :
    d.graphImage V E ⊆ d.graphImage W F := by
  rintro z (⟨v,hv,rfl⟩ | hz)
  · exact Or.inl ⟨v,hV hv,rfl⟩
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hef,hz⟩ := Set.mem_iUnion.mp he
    exact Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hE hef,hz⟩⟩)

private theorem path_start_mem_annular (P : GraphPath G) : P.start ∈ P.vertexSet := ⟨0,rfl⟩
private theorem path_finish_mem_annular (P : GraphPath G) : P.finish ∈ P.vertexSet :=
  ⟨Fin.last _,rfl⟩

def RailedAnnulus.workOuterRow : Fin a :=
  ⟨0, by have := R.circles_at_least_two; omega⟩

theorem RailedAnnulus.workOuter_boundary :
    (R.circle R.workOuterRow).disk.boundary = D.outer.boundary := by
  rw [(R.circle R.workOuterRow).disk.boundary_eq_frontier,D.outer.boundary_eq_frontier,
    ← (R.circle R.workOuterRow).disk.interior_closedDisk_eq_openDisk,
    ← D.outer.interior_closedDisk_eq_openDisk,R.outer_boundary R.workOuterRow rfl]

noncomputable def RailedAnnulus.workFirstPrefix (r : Fin a) (t : Fin s) :
    AnnularRailInterval (R.rail t) 0 (R.gridContact (r,t)).lo :=
  Classical.choice (AnnularRailInterval.exists_of_le (by simp))

theorem RailedAnnulus.workPrefix_image_subset (r : Fin a) (t : Fin s) :
    D.drawing.pathImage (R.workFirstPrefix r t).path ⊆ D.drawing.pathImage (R.rail t) :=
  graphImage_mono_annular _ (R.workFirstPrefix r t).vertex_subset (R.workFirstPrefix r t).edge_subset

/-- The prefix to the first physical contact, unlike the full rail,
has exactly one vertex on the specified nested row. -/
theorem RailedAnnulus.workPrefix_vertex_inner (r : Fin a) (t : Fin s) :
    (R.workFirstPrefix r t).path.vertexSet ∩ (R.circle r).cycle.vertexSet =
      {(R.workFirstPrefix r t).path.finish} := by
  let Q := R.workFirstPrefix r t
  let K := R.gridContact (r,t)
  ext v
  constructor
  · rintro ⟨hp,hc⟩
    obtain ⟨j,hj,hk,he⟩ := Q.vertices ▸ hp
    have hcontact : (R.rail t).vertex j ∈ K.arc.path.vertexSet :=
      K.vertices.symm ▸ ⟨⟨j,rfl⟩,he.symm ▸ hc⟩
    have hlo := (K.arc.index_of_vertex j hcontact).1
    have eq : j = K.lo := Fin.ext (Nat.le_antisymm hk hlo)
    exact he.symm.trans ((congrArg (R.rail t).vertex eq).trans Q.finishes.symm)
  · rintro h
    have he : v = Q.path.finish := h
    rw [he]
    exact ⟨path_finish_mem_annular _,Q.finishes.symm ▸ K.lo_row⟩

theorem RailedAnnulus.workPrefix_outer (r : Fin a) (t : Fin s) :
    D.drawing.pathImage (R.workFirstPrefix r t).path ∩ D.outer.boundary =
      {D.drawing.vertexPoint (R.workFirstPrefix r t).path.start} := by
  let Q := R.workFirstPrefix r t
  have starts : Q.path.start = (R.rail t).start := Q.starts
  ext z
  constructor
  · rintro ⟨hQ,hb⟩
    have hh : z ∈ D.drawing.cycleImage (R.circle R.workOuterRow).cycle ∩
        D.drawing.pathImage (R.rail t) :=
      ⟨(R.circle R.workOuterRow).image_eq_boundary.symm ▸ (R.workOuter_boundary.symm ▸ hb),
        R.workPrefix_image_subset r t hQ⟩
    rw [R.outer_contact_endpoint R.workOuterRow t rfl,← starts] at hh
    exact hh
  · rintro h
    have he : z = D.drawing.vertexPoint Q.path.start := h
    rw [he]
    exact ⟨Or.inl ⟨_,path_start_mem_annular _,rfl⟩,starts.symm ▸ R.start_on_outer t⟩

theorem RailedAnnulus.workPrefix_in_outer (r : Fin a) (t : Fin s) :
    D.drawing.pathImage (R.workFirstPrefix r t).path ⊆ D.outer.closedDisk :=
  (R.workPrefix_image_subset r t).trans ((R.rail_in_annulus t).trans sdiff_subset)

theorem RailedAnnulus.workPrefix_disjoint (r : Fin a) (t u : Fin s) (h : t ≠ u) :
    Disjoint (R.workFirstPrefix r t).path.vertexSet (R.workFirstPrefix r u).path.vertexSet :=
  (R.rails_disjoint t u h).mono (R.workFirstPrefix r t).vertex_subset (R.workFirstPrefix r u).vertex_subset

private theorem graphImage_union_annular (d : LocalDrawing G)
    (V W : Set G.Vertex) (E F : Set G.Edge) :
    d.graphImage (V ∪ W) (E ∪ F) = d.graphImage V E ∪ d.graphImage W F := by
  ext z
  simp only [LocalDrawing.graphImage,mem_union,mem_image,mem_iUnion]
  aesop

/-- The two actual rail prefixes, joined at their unique contacts by
an actual path on a strictly nested row, give a genuine outer crosscut. -/
theorem RailedAnnulus.workPrefix_crosscut (r : Fin a) (t u : Fin s) (hr : 0 < r.val)
    (htu : t ≠ u) (c : GraphPath G)
    (hcv : c.vertexSet ⊆ (R.circle r).cycle.vertexSet)
    (hce : c.edgeSet ⊆ (R.circle r).cycle.edgeSet)
    (hcs : c.start = (R.workFirstPrefix r t).path.finish)
    (hct : c.finish = (R.workFirstPrefix r u).path.finish) :
    ∃ p : GraphPath G, p.start = (R.rail t).start ∧ p.finish = (R.rail u).start ∧
      p.edgeSet = (R.workFirstPrefix r t).path.edgeSet ∪ c.edgeSet ∪ (R.workFirstPrefix r u).path.edgeSet ∧
      p.vertexSet = (R.workFirstPrefix r t).path.vertexSet ∪ c.vertexSet ∪ (R.workFirstPrefix r u).path.vertexSet ∧
      D.drawing.pathImage p = D.drawing.pathImage (R.workFirstPrefix r t).path ∪
        D.drawing.pathImage c ∪ D.drawing.pathImage (R.workFirstPrefix r u).path ∧
      0 < p.length ∧ p.edgeSet ⊆ D.drawing.localEdges ∧
      D.drawing.pathImage p ⊆ D.outer.closedDisk ∧
      D.drawing.pathInterior p ⊆ D.outer.openDisk := by
  let a := (R.workFirstPrefix r t).path
  let b := (R.workFirstPrefix r u).path
  have ha : a.vertexSet ∩ c.vertexSet = {a.finish} := by
    refine Subset.antisymm ?_ ?_
    · rw [← R.workPrefix_vertex_inner r t]
      exact fun _ h => ⟨h.1,hcv h.2⟩
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz, ← hcs]
      exact ⟨hcs.symm ▸ path_finish_mem_annular _,path_start_mem_annular _⟩
  have hb : c.vertexSet ∩ b.vertexSet = {b.finish} := by
    refine Subset.antisymm ?_ ?_
    · rw [← R.workPrefix_vertex_inner r u]
      exact fun _ h => ⟨h.2,hcv h.1⟩
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz, ← hct]
      exact ⟨path_finish_mem_annular _,hct.symm ▸ path_finish_mem_annular _⟩
  obtain ⟨p,hpl,hps,hpt,hpv,hpe⟩ :=
    annular_rail_arc_rail hcs.symm hct ha hb (R.workPrefix_disjoint r t u htu)
  have hpimg : D.drawing.pathImage p = D.drawing.pathImage a ∪
      D.drawing.pathImage c ∪ D.drawing.pathImage b := by
    unfold LocalDrawing.pathImage
    rw [hpv,hpe,graphImage_union_annular,graphImage_union_annular]
  have hsep : (R.circle r).disk.closedDisk ⊆ D.outer.openDisk := by
    have hh := R.nested R.workOuterRow r hr
    rw [← (R.circle R.workOuterRow).disk.interior_closedDisk_eq_openDisk,R.outer_boundary R.workOuterRow rfl,
      D.outer.interior_closedDisk_eq_openDisk] at hh
    exact hh
  have hci : D.drawing.pathImage c ⊆ D.outer.openDisk := by
    refine (graphImage_mono_annular D.drawing hcv hce).trans ?_
    change D.drawing.cycleImage (R.circle r).cycle ⊆ D.outer.openDisk
    rw [(R.circle r).image_eq_boundary,(R.circle r).disk.boundary_eq_closed_sdiff_open]
    exact sdiff_subset.trans hsep
  have hcc : D.outer.openDisk ⊆ D.outer.closedDisk := by
    rw [← D.outer.interior_closedDisk_eq_openDisk]
    exact interior_subset
  have hpc : D.drawing.pathImage p ⊆ D.outer.closedDisk := by
    rw [hpimg]
    exact union_subset (union_subset (R.workPrefix_in_outer r t) (hci.trans hcc))
      (R.workPrefix_in_outer r u)
  refine ⟨p,hps.trans (R.workFirstPrefix r t).starts,hpt.trans (R.workFirstPrefix r u).starts,
    hpe,hpv,hpimg,?_,?_,hpc,?_⟩
  · by_contra! hn
    have he : p.start = p.finish := by
      apply congrArg p.vertex
      apply Fin.ext
      exact (Nat.eq_zero_of_le_zero hn).symm
    exact Set.disjoint_left.mp (R.workPrefix_disjoint r t u htu) (path_start_mem_annular a)
      ((hps.symm.trans (he.trans hpt)) ▸ path_start_mem_annular b)
  · rw [hpe]
    exact union_subset (union_subset ((R.workFirstPrefix r t).edge_subset.trans (R.rail_edges_local t))
      (hce.trans (R.circle r).edges_local)) ((R.workFirstPrefix r u).edge_subset.trans (R.rail_edges_local u))
  · intro z hz
    by_contra hh
    have hb' : z ∈ D.outer.boundary := by
      rw [D.outer.boundary_eq_closed_sdiff_open]
      exact ⟨hpc hz.1,hh⟩
    have hu' := hz.1
    rw [hpimg] at hu'
    rcases hu' with (h | h) | h
    · have he : z ∈ ({D.drawing.vertexPoint a.start} : Set Plane) := by rw [← R.workPrefix_outer r t]; exact ⟨h,hb'⟩
      exact hz.2 (Or.inl ((Set.mem_singleton_iff.mp he).trans (congrArg D.drawing.vertexPoint hps.symm)))
    · exact hh (hci h)
    · have he : z ∈ ({D.drawing.vertexPoint b.start} : Set Plane) := by rw [← R.workPrefix_outer r u]; exact ⟨h,hb'⟩
      exact hz.2 (Or.inr ((Set.mem_singleton_iff.mp he).trans (congrArg D.drawing.vertexPoint hpt.symm)))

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
theorem RailedAnnulus.workQuartet_routes (r : Fin a) (t u v w : Fin s) (hr : 0 < r.val)
    (htu : t ≠ u) (hvw : v ≠ w) (htv : t ≠ v) (htw : t ≠ w)
    (huv : u ≠ v) (huw : u ≠ w) (c b : GraphPath G)
    (hcv : c.vertexSet ⊆ (R.circle r).cycle.vertexSet)
    (hce : c.edgeSet ⊆ (R.circle r).cycle.edgeSet)
    (hbv : b.vertexSet ⊆ (R.circle r).cycle.vertexSet)
    (hbe : b.edgeSet ⊆ (R.circle r).cycle.edgeSet)
    (hcs : c.start = (R.workFirstPrefix r t).path.finish) (hct : c.finish = (R.workFirstPrefix r u).path.finish)
    (hbs : b.start = (R.workFirstPrefix r v).path.finish) (hbt : b.finish = (R.workFirstPrefix r w).path.finish)
    (hc_b : Disjoint c.vertexSet b.vertexSet)
    (hc_v : (R.workFirstPrefix r v).path.finish ∉ c.vertexSet)
    (hc_w : (R.workFirstPrefix r w).path.finish ∉ c.vertexSet)
    (hb_t : (R.workFirstPrefix r t).path.finish ∉ b.vertexSet)
    (hb_u : (R.workFirstPrefix r u).path.finish ∉ b.vertexSet) :
    ∃ p q : GraphPath G, p.start = (R.rail t).start ∧ p.finish = (R.rail u).start ∧
      q.start = (R.rail v).start ∧ q.finish = (R.rail w).start ∧
      0 < p.length ∧ 0 < q.length ∧ p.edgeSet ⊆ D.drawing.localEdges ∧
      q.edgeSet ⊆ D.drawing.localEdges ∧ D.drawing.pathInterior p ⊆ D.outer.openDisk ∧
      D.drawing.pathImage q ⊆ D.outer.closedDisk ∧
      Disjoint (D.drawing.pathImage p) (D.drawing.pathImage q) := by
  obtain ⟨p,hps,hpt,_,hpv,_,hpl,hpe,_,hpi⟩ := R.workPrefix_crosscut r t u hr htu c hcv hce hcs hct
  obtain ⟨q,hqs,hqt,_,hqv,_,hql,hqe,hqc,_⟩ := R.workPrefix_crosscut r v w hr hvw b hbv hbe hbs hbt
  have miss (k : Fin s) (A : GraphPath G) (hA : A.vertexSet ⊆ (R.circle r).cycle.vertexSet)
      (h : (R.workFirstPrefix r k).path.finish ∉ A.vertexSet) :
      Disjoint (R.workFirstPrefix r k).path.vertexSet A.vertexSet := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have he : z ∈ (R.workFirstPrefix r k).path.vertexSet ∩ (R.circle r).cycle.vertexSet := ⟨hz,hA hz'⟩
    rw [R.workPrefix_vertex_inner r k,Set.mem_singleton_iff] at he
    exact h (he ▸ hz')
  have hd : Disjoint p.vertexSet q.vertexSet := by
    rw [hpv,hqv]
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
    · exact Set.disjoint_left.mp (R.workPrefix_disjoint r t v htv) hx hy
    · exact Set.disjoint_left.mp (miss t b hbv hb_t) hx hy
    · exact Set.disjoint_left.mp (R.workPrefix_disjoint r t w htw) hx hy
    · exact Set.disjoint_left.mp (miss v c hcv hc_v) hy hx
    · exact Set.disjoint_left.mp hc_b hx hy
    · exact Set.disjoint_left.mp (miss w c hcv hc_w) hy hx
    · exact Set.disjoint_left.mp (R.workPrefix_disjoint r u v huv) hx hy
    · exact Set.disjoint_left.mp (miss u b hbv hb_u) hx hy
    · exact Set.disjoint_left.mp (R.workPrefix_disjoint r u w huw) hx hy
  exact ⟨p,q,hps,hpt,hqs,hqt,hpl,hql,hpe,hqe,hpi,hqc,drawn_disjoint hd⟩

end Q23.Repair
#print axioms Q23.Repair.RailedAnnulus.workQuartet_routes
