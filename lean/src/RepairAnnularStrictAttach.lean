import RepairAnnularStrictCrop

open Set
namespace Q23.Repair.AnnularSlit
noncomputable section
variable {G : FiniteMultigraph} {m n : ℕ} {A : AnnularPointGrid G n}
local instance (r : Fin (2*n+2)) : NeZero (A.row r).length :=
  ⟨by have := (A.row r).length_ge_two; omega⟩
variable (D : AnnularGridCoordinates A) (hm : m+1 ≤ n)
variable (f : Fin (2*m+2) ↪o Fin (2*n+2))

private def cropV : Set G.Vertex :=
  (⋃ r, ((strictCrop D hm f).row r).vertexSet) ∪
    ⋃ t, ((strictCrop D hm f).rail t).vertexSet

private theorem crop_edge_end_support {e : G.Edge} (he : e ∈ (strictCrop D hm f).edgeSupport) :
    G.src e ∈ cropV D hm f ∧ G.dst e ∈ cropV D hm f := by
  rcases he with h | h
  · obtain ⟨r,⟨i,rfl⟩⟩ := mem_iUnion.mp h
    rcases ((strictCrop D hm f).row r).incidence i with q | q <;>
      exact ⟨Or.inl (mem_iUnion.mpr ⟨r,⟨_,q.1.symm⟩⟩),
        Or.inl (mem_iUnion.mpr ⟨r,⟨_,q.2.symm⟩⟩)⟩
  · obtain ⟨t,⟨i,rfl⟩⟩ := mem_iUnion.mp h
    rcases ((strictCrop D hm f).rail t).incidence i with q | q <;>
      exact ⟨Or.inr (mem_iUnion.mpr ⟨t,⟨_,q.1.symm⟩⟩),
        Or.inr (mem_iUnion.mpr ⟨t,⟨_,q.2.symm⟩⟩)⟩

private theorem crop_path_support (Q : GraphPath G) (hs : Q.start ∈ cropV D hm f)
    (hE : Q.edgeSet ⊆ (strictCrop D hm f).edgeSupport) :
    Q.vertexSet ⊆ cropV D hm f := by
  rintro v ⟨i,rfl⟩
  refine Fin.cases hs (fun j => ?_) i
  have h := crop_edge_end_support D hm f (hE ⟨j,rfl⟩)
  rcases Q.incidence j with q | q
  · exact q.2 ▸ h.2
  · exact q.1 ▸ h.1

private theorem crop_support_edges : (strictCrop D hm f).edgeSupport ⊆ A.edgeSupport := by
  intro e h
  rcases h with h | h
  · obtain ⟨r,hr⟩ := mem_iUnion.mp h
    exact Or.inl (mem_iUnion.mpr ⟨middleRow hm r,by simpa [strictCrop] using hr⟩)
  · obtain ⟨t,ht⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨f t,(cropRail hm (f t)).cut.edge_subset ht⟩)

private def outerBuffer (t : Fin (2*n+2)) :
    AnnularRailInterval (A.rail t) 0 (A.contact (loRow hm) t) :=
  Classical.choice (AnnularRailInterval.exists_of_le (by simp))

private def innerBuffer (t : Fin (2*n+2)) :
    AnnularRailInterval (A.rail t) (A.contact (hiRow hm) t) (Fin.last (A.rail t).length) :=
  Classical.choice (AnnularRailInterval.exists_of_le (by simp; have := (A.contact (hiRow hm) t).isLt; omega))

private theorem lo_le (r : Fin (2*m+2)) (t : Fin (2*n+2)) :
    (A.contact (loRow hm) t).val ≤ (A.contact (middleRow hm r) t).val := by
  by_cases he : r = 0
  · subst r; exact le_rfl
  · exact (A.contact_order _ _ _ (middleRow_mono hm (Fin.pos_iff_ne_zero.mpr he))).le

private theorem le_hi (r : Fin (2*m+2)) (t : Fin (2*n+2)) :
    (A.contact (middleRow hm r) t).val ≤ (A.contact (hiRow hm) t).val := by
  rcases lt_or_eq_of_le (Fin.le_last r) with h | rfl
  · exact (A.contact_order _ _ _ (middleRow_mono hm h)).le
  · exact le_rfl

private theorem prefix_crop_overlap (t : Fin (2*n+2)) :
    (outerBuffer (A := A) hm t).path.vertexSet ∩ cropV D hm f ⊆ {A.point (loRow hm) t} := by
  rintro v ⟨hv,hc⟩
  obtain ⟨i,hi⟩ := (outerBuffer hm t).vertex_subset hv
  subst v
  have hil := ((outerBuffer hm t).index_of_vertex i hv).2
  have conclude (h : (A.contact (loRow hm) t).val ≤ i.val) :
      (A.rail t).vertex i ∈ ({A.point (loRow hm) t} : Set G.Vertex) :=
    Set.mem_singleton_iff.mpr (congrArg (A.rail t).vertex (Fin.ext (Nat.le_antisymm hil h)))
  rcases hc with h | h
  · obtain ⟨r,hr⟩ := mem_iUnion.mp h
    rw [show ((strictCrop D hm f).row r).vertexSet = (A.row (middleRow hm r)).vertexSet from
      rotateCircle_vertexSet _ _] at hr
    have he := A.row_rail_unique (middleRow hm r) t hr ⟨i,rfl⟩
    have hi := (A.rail t).vertex_injective he
    exact conclude (hi.symm ▸ lo_le hm r t)
  · obtain ⟨u,hu⟩ := mem_iUnion.mp h
    change (A.rail t).vertex i ∈ (cropRail hm (f u)).cut.path.vertexSet at hu
    have htu : t = f u := by
      by_contra hn
      exact Set.disjoint_left.mp (A.rails_disjoint _ _ hn) ⟨i,rfl⟩ ((cropRail hm _).cut.vertex_subset hu)
    subst t
    exact conclude ((cropRail hm _).cut.index_of_vertex i hu).1

private theorem suffix_crop_overlap (t : Fin (2*n+2)) :
    (innerBuffer (A := A) hm t).path.vertexSet ∩ cropV D hm f ⊆ {A.point (hiRow hm) t} := by
  rintro v ⟨hv,hc⟩
  obtain ⟨i,hi⟩ := (innerBuffer hm t).vertex_subset hv
  subst v
  have hil := ((innerBuffer hm t).index_of_vertex i hv).1
  have conclude (h : i.val ≤ (A.contact (hiRow hm) t).val) :
      (A.rail t).vertex i ∈ ({A.point (hiRow hm) t} : Set G.Vertex) :=
    Set.mem_singleton_iff.mpr (congrArg (A.rail t).vertex (Fin.ext (Nat.le_antisymm h hil)))
  rcases hc with h | h
  · obtain ⟨r,hr⟩ := mem_iUnion.mp h
    rw [show ((strictCrop D hm f).row r).vertexSet = (A.row (middleRow hm r)).vertexSet from
      rotateCircle_vertexSet _ _] at hr
    have he := A.row_rail_unique (middleRow hm r) t hr ⟨i,rfl⟩
    have hi := (A.rail t).vertex_injective he
    exact conclude (hi.symm ▸ le_hi hm r t)
  · obtain ⟨u,hu⟩ := mem_iUnion.mp h
    change (A.rail t).vertex i ∈ (cropRail hm (f u)).cut.path.vertexSet at hu
    have htu : t = f u := by
      by_contra hn
      exact Set.disjoint_left.mp (A.rails_disjoint _ _ hn) ⟨i,rfl⟩ ((cropRail hm _).cut.vertex_subset hu)
    subst t
    exact conclude ((cropRail hm _).cut.index_of_vertex i hu).2

private theorem buffers_disjoint (t u : Fin (2*n+2)) :
    Disjoint (outerBuffer (A := A) hm t).path.vertexSet (innerBuffer (A := A) hm u).path.vertexSet := by
  by_cases h : t = u
  · subst u
    apply (outerBuffer hm t).disjoint_of_intervals (innerBuffer hm t)
    exact A.contact_order _ _ _ (middleRow_mono hm (by
      change (0 : ℕ) < 2*m+1
      omega))
  · exact (A.rails_disjoint t u h).mono (outerBuffer hm t).vertex_subset
      (innerBuffer hm u).vertex_subset

/-- Add the two original rail buffers to a genuine crop linkage route.
This is exact on vertices and edges, and never visits another paired
endpoint between the crop and its extension. -/
theorem strict_crop_attach (x y : Fin (2*m+2)) (Q : GraphPath G)
    (hS : Q.start = ((strictCrop D hm f).rail x).start)
    (hT : Q.finish = ((strictCrop D hm f).rail y).finish)
    (hE : Q.edgeSet ⊆ (strictCrop D hm f).edgeSupport) :
    ∃ P : GraphPath G, P.start = (A.rail (f x)).start ∧ P.finish = (A.rail (f y)).finish ∧
      P.vertexSet = (outerBuffer (A := A) hm (f x)).path.vertexSet ∪ Q.vertexSet ∪
        (innerBuffer (A := A) hm (f y)).path.vertexSet ∧
      P.edgeSet ⊆ A.edgeSupport := by
  let L := outerBuffer (A := A) hm (f x)
  let U := innerBuffer (A := A) hm (f y)
  have hs : Q.start = L.path.finish :=
    hS.trans ((cropRail hm (f x)).cut.starts.trans L.finishes.symm)
  have ht : Q.finish = U.path.start :=
    hT.trans ((cropRail hm (f y)).cut.finishes.trans U.starts.symm)
  have hV : Q.vertexSet ⊆ cropV D hm f :=
    crop_path_support D hm f Q (Or.inr (mem_iUnion.mpr ⟨x,⟨0,hS.symm⟩⟩)) hE
  have hIntL : L.path.vertexSet ∩ Q.vertexSet = {L.path.finish} := by
    refine subset_antisymm ?_ ?_
    · have h := prefix_crop_overlap D hm f (f x)
      rw [show A.point (loRow hm) (f x) = L.path.finish from L.finishes.symm] at h
      exact fun _ hz => h ⟨hz.1,hV hz.2⟩
    · rintro v hv
      rw [Set.mem_singleton_iff.mp hv]
      exact ⟨⟨Fin.last _,rfl⟩,hs ▸ (show Q.start ∈ Q.vertexSet from ⟨0,rfl⟩)⟩
  obtain ⟨M,_,hMs,hMt,hMv,hMe⟩ := graphPath_concat_exists _ _ hs.symm hIntL
  have hIntR : M.vertexSet ∩ U.path.vertexSet = {M.finish} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      rw [hMv] at hz
      rcases hz.1 with hl | hq
      · exact (Set.disjoint_left.mp (buffers_disjoint hm (f x) (f y)) hl hz.2).elim
      · have h := suffix_crop_overlap D hm f (f y)
        rw [show A.point (hiRow hm) (f y) = M.finish from U.starts.symm.trans (ht.symm.trans hMt.symm)] at h
        exact h ⟨hz.2,hV hq⟩
    · rintro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨⟨Fin.last _,rfl⟩,(hMt.trans ht).symm ▸ (show U.path.start ∈ U.path.vertexSet from ⟨0,rfl⟩)⟩
  obtain ⟨P,_,hPs,hPt,hPv,hPe⟩ := graphPath_concat_exists _ _ (hMt.trans ht) hIntR
  refine ⟨P,hPs.trans (hMs.trans L.starts),hPt.trans U.finishes,by rw [hPv,hMv],?_⟩
  rw [hPe,hMe]
  exact union_subset (union_subset
    (fun _ h => Or.inr (mem_iUnion.mpr ⟨f x,L.edge_subset h⟩))
    (hE.trans (crop_support_edges D hm f)))
    (fun _ h => Or.inr (mem_iUnion.mpr ⟨f y,U.edge_subset h⟩))

private theorem old_boundary_crop_disjoint (r : Fin (2*n+2))
    (hr : r = 0 ∨ r = Fin.last (2*n+1)) :
    Disjoint (cropV D hm f) (A.row r).vertexSet := by
  apply Set.disjoint_left.mpr
  intro v hv hv'
  rcases hv with h | h
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hn : middleRow hm j ≠ r := by
      intro he
      have hh := middleRow_internal hm j
      rcases hr with rfl | rfl
      · rw [he] at hh; exact (by simpa using hh.1 : False)
      · rw [he] at hh; exact (by simpa using hh.2 : False)
    exact Set.disjoint_left.mp (A.rows_disjoint _ _ hn)
      (by simpa [strictCrop] using hj) hv'
  · obtain ⟨t,ht⟩ := mem_iUnion.mp h
    have hvR := (cropRail hm (f t)).cut.vertex_subset ht
    have he := A.row_rail_unique r (f t) hv' hvR
    have hv' : A.point r (f t) ∈ (cropRail hm (f t)).cut.path.vertexSet := he ▸ ht
    have hh := (cropRail hm (f t)).cut.index_of_vertex (A.contact r (f t)) hv'
    rcases hr with rfl | rfl
    · exact (not_le_of_gt (A.contact_order _ _ _ (middleRow_internal hm 0).1)) hh.1
    · exact (not_le_of_gt (A.contact_order _ _ _ (middleRow_internal hm (Fin.last (2*m+1))).2)) hh.2

private theorem outer_buffer_contact (D : AnnularGridCoordinates A) (t : Fin (2*n+2)) :
    (outerBuffer (A := A) hm t).path.vertexSet ∩ (A.row 0).vertexSet ⊆ {(A.rail t).start} := by
  rintro v ⟨hv,hr⟩
  have he := A.row_rail_unique 0 t hr ((outerBuffer hm t).vertex_subset hv)
  exact Set.mem_singleton_iff.mpr (he.trans (congrArg (A.rail t).vertex (D.railZero t)))

private theorem inner_buffer_contact (D : AnnularGridCoordinates A) (t : Fin (2*n+2)) :
    (innerBuffer (A := A) hm t).path.vertexSet ∩ (A.row (Fin.last (2*n+1))).vertexSet ⊆
      {(A.rail t).finish} := by
  rintro v ⟨hv,hr⟩
  have he := A.row_rail_unique (Fin.last (2*n+1)) t hr ((innerBuffer hm t).vertex_subset hv)
  exact Set.mem_singleton_iff.mpr (he.trans (congrArg (A.rail t).vertex (D.railLast t)))

private theorem outer_buffer_avoids_inner (t : Fin (2*n+2)) :
    Disjoint (outerBuffer (A := A) hm t).path.vertexSet (A.row (Fin.last (2*n+1))).vertexSet := by
  apply Set.disjoint_left.mpr
  intro v hv hr
  have he := A.row_rail_unique _ t hr ((outerBuffer hm t).vertex_subset hv)
  have hl := ((outerBuffer hm t).index_of_vertex _ (he ▸ hv)).2
  exact (not_le_of_gt (A.contact_order _ _ _ (middleRow_internal hm 0).2)) hl

private theorem inner_buffer_avoids_outer (t : Fin (2*n+2)) :
    Disjoint (innerBuffer (A := A) hm t).path.vertexSet (A.row 0).vertexSet := by
  apply Set.disjoint_left.mpr
  intro v hv hr
  have he := A.row_rail_unique _ t hr ((innerBuffer hm t).vertex_subset hv)
  have hl := ((innerBuffer hm t).index_of_vertex _ (he ▸ hv)).1
  exact (not_le_of_gt (A.contact_order _ _ _ (middleRow_internal hm (Fin.last (2*m+1))).1)) hl

/-- A full disjoint linkage on the actual crop extends to a disjoint
linkage of the original endpoint families, touching each original
boundary row only at the prescribed endpoint. -/
theorem strict_crop_attach_family
    (x y : Fin (m+1) ↪ Fin (2*m+2)) (Q : Fin (m+1) → GraphPath G)
    (hQ : ∀ i, (Q i).start = ((strictCrop D hm f).rail (x i)).start ∧
      (Q i).finish = ((strictCrop D hm f).rail (y i)).finish ∧
      (Q i).edgeSet ⊆ (strictCrop D hm f).edgeSupport)
    (hD : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet) :
    ∃ P : Fin (m+1) → GraphPath G,
      (∀ i, (P i).start = (A.rail (f (x i))).start ∧ (P i).finish = (A.rail (f (y i))).finish ∧
        (P i).edgeSet ⊆ A.edgeSupport ∧
        (P i).vertexSet ∩ (A.row 0).vertexSet ⊆ {(P i).start} ∧
        (P i).vertexSet ∩ (A.row (Fin.last (2*n+1))).vertexSet ⊆ {(P i).finish}) ∧
      ∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet := by
  choose P hPs hPt hPv hPe using fun i => strict_crop_attach D hm f (x i) (y i) (Q i)
    (hQ i).1 (hQ i).2.1 (hQ i).2.2
  have inCrop (i : Fin (m+1)) : (Q i).vertexSet ⊆ cropV D hm f :=
    crop_path_support D hm f (Q i) (Or.inr (mem_iUnion.mpr ⟨x i,⟨0,(hQ i).1.symm⟩⟩)) (hQ i).2.2
  have prefix_no (i j : Fin (m+1)) (h : i ≠ j) :
      Disjoint (outerBuffer (A := A) hm (f (x i))).path.vertexSet (Q j).vertexSet := by
    apply Set.disjoint_left.mpr
    intro v hv hq
    have he := Set.mem_singleton_iff.mp (prefix_crop_overlap D hm f (f (x i)) ⟨hv,inCrop j hq⟩)
    have hi : v ∈ (Q i).vertexSet := by
      have hh : (Q i).start = A.point (loRow hm) (f (x i)) :=
        (hQ i).1.trans (cropRail hm (f (x i))).cut.starts
      rw [he,← hh]
      exact ⟨0,rfl⟩
    exact Set.disjoint_left.mp (hD i j h) hi hq
  have suffix_no (i j : Fin (m+1)) (h : i ≠ j) :
      Disjoint (innerBuffer (A := A) hm (f (y i))).path.vertexSet (Q j).vertexSet := by
    apply Set.disjoint_left.mpr
    intro v hv hq
    have he := Set.mem_singleton_iff.mp (suffix_crop_overlap D hm f (f (y i)) ⟨hv,inCrop j hq⟩)
    have hi : v ∈ (Q i).vertexSet := by
      have hh : (Q i).finish = A.point (hiRow hm) (f (y i)) :=
        (hQ i).2.1.trans (cropRail hm (f (y i))).cut.finishes
      rw [he,← hh]
      exact ⟨Fin.last _,rfl⟩
    exact Set.disjoint_left.mp (hD i j h) hi hq
  refine ⟨P,fun i => ⟨hPs i,hPt i,hPe i,?_,?_⟩,?_⟩
  · rintro z ⟨hz,hr⟩
    rw [hPv i] at hz
    rcases hz with (h | h) | h
    · rw [hPs]; exact outer_buffer_contact hm D _ ⟨h,hr⟩
    · exact (Set.disjoint_left.mp (old_boundary_crop_disjoint D hm f 0 (Or.inl rfl)) (inCrop i h) hr).elim
    · exact (Set.disjoint_left.mp (inner_buffer_avoids_outer hm _) h hr).elim
  · rintro z ⟨hz,hr⟩
    rw [hPv i] at hz
    rcases hz with (h | h) | h
    · exact (Set.disjoint_left.mp (outer_buffer_avoids_inner hm _) h hr).elim
    · exact (Set.disjoint_left.mp (old_boundary_crop_disjoint D hm f _ (Or.inr rfl)) (inCrop i h) hr).elim
    · rw [hPt]; exact inner_buffer_contact hm D _ ⟨h,hr⟩
  · intro i j h
    rw [hPv i,hPv j]
    apply Set.disjoint_left.mpr
    intro v hv hw
    rcases hv with (hv | hv) | hv <;> rcases hw with (hw | hw) | hw
    · exact Set.disjoint_left.mp (A.rails_disjoint _ _ (f.injective.ne (x.injective.ne h)))
        ((outerBuffer hm _).vertex_subset hv) ((outerBuffer hm _).vertex_subset hw)
    · exact Set.disjoint_left.mp (prefix_no i j h) hv hw
    · exact Set.disjoint_left.mp (buffers_disjoint hm _ _) hv hw
    · exact Set.disjoint_left.mp (prefix_no j i h.symm) hw hv
    · exact Set.disjoint_left.mp (hD i j h) hv hw
    · exact Set.disjoint_left.mp (suffix_no j i h.symm) hw hv
    · exact Set.disjoint_left.mp (buffers_disjoint hm _ _) hw hv
    · exact Set.disjoint_left.mp (suffix_no i j h) hv hw
    · exact Set.disjoint_left.mp (A.rails_disjoint _ _ (f.injective.ne (y.injective.ne h)))
        ((innerBuffer hm _).vertex_subset hv) ((innerBuffer hm _).vertex_subset hw)

#print axioms strict_crop_attach_family
#print axioms strict_crop_attach
end
end Q23.Repair.AnnularSlit
