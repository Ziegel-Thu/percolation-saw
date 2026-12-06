import RepairAnnularQuotientContacts
import RepairTightenFiniteCycles
import RepairAnnularPointContact

open Set
namespace Q23.Repair.GridContactCollapse
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} (X : GridContactCollapse R)

private theorem outer_boundary_fixed (z : Plane) (hz : z ∈ A.outer.boundary) : X.map z = z := by
  apply X.fixed
  intro h
  rw [A.outer.boundary_eq_closed_sdiff_open] at hz
  exact hz.2 h.1

private theorem inner_boundary_fixed (z : Plane) (hz : z ∈ A.inner.boundary) : X.map z = z := by
  apply X.fixed
  intro h
  rw [A.inner.boundary_eq_closed_sdiff_open] at hz
  exact h.2 hz.1

private theorem boundary_from_closed_eq {J K : JordanDisk} (h : J.closedDisk = K.closedDisk) :
    J.boundary = K.boundary := by
  rw [J.boundary_eq_frontier,K.boundary_eq_frontier,← J.interior_closedDisk_eq_openDisk,
    ← K.interior_closedDisk_eq_openDisk,h]

private theorem quotient_outer {r : Fin a} (J : X.QuotientRow r) (hr : r.val = 0) :
    J.row.disk.closedDisk = A.outer.closedDisk := by
  apply JordanDisk.closedDisk_eq_of_boundary_eq
  rw [← J.boundary,boundary_from_closed_eq (R.outer_boundary r hr)]
  exact image_congr (fun z hz => X.outer_boundary_fixed z hz) |>.trans (Set.image_id _)

private theorem quotient_inner {r : Fin a} (J : X.QuotientRow r) (hr : r.val+1 = a) :
    J.row.disk.closedDisk = A.inner.closedDisk := by
  apply JordanDisk.closedDisk_eq_of_boundary_eq
  rw [← J.boundary,boundary_from_closed_eq (R.inner_boundary r hr)]
  exact image_congr (fun z hz => X.inner_boundary_fixed z hz) |>.trans (Set.image_id _)

private theorem rail_start_boundary {t : Fin s} (P : X.QuotientRail t) :
    X.drawing.vertexPoint P.path.start ∈ A.outer.boundary := by
  rw [P.starts,X.quotient_point,X.outer_boundary_fixed _ (R.start_on_outer t)]
  exact R.start_on_outer t

private theorem rail_finish_boundary {t : Fin s} (P : X.QuotientRail t) :
    X.drawing.vertexPoint P.path.finish ∈ A.inner.boundary := by
  rw [P.finishes,X.quotient_point,X.inner_boundary_fixed _ (R.finish_on_inner t)]
  exact R.finish_on_inner t

private theorem quotient_rail_pos {t : Fin s} (P : X.QuotientRail t) : 0 < P.path.length := by
  by_contra! h
  have h0 : P.path.start = P.path.finish := congrArg P.path.vertex
    (Fin.ext (by simpa using (Nat.eq_zero_of_le_zero h).symm))
  have hl := X.rail_start_boundary P
  have hr := X.rail_finish_boundary P
  rw [← h0,A.inner.boundary_eq_closed_sdiff_open] at hr
  rw [A.outer.boundary_eq_closed_sdiff_open] at hl
  exact hl.2 (A.inner_inside hr.1)

private theorem prefix_image_in_rail {P : GraphPath X.graph} {j : Fin (P.length+1)}
    (F : AnnularRailInterval P 0 j) :
    X.drawing.pathImage F.path ⊆ X.drawing.pathImage P := by
  rintro z (⟨v,hv,rfl⟩ | hz)
  · exact Or.inl ⟨v,F.vertex_subset hv,rfl⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp hz
    obtain ⟨he,hz⟩ := mem_iUnion.mp he
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨F.edge_subset he,hz⟩⟩)

private theorem prefix_connected {P : GraphPath X.graph} {j : Fin (P.length+1)}
    (F : AnnularRailInterval P 0 j) :
    IsPreconnected (X.drawing.pathImage F.path) := by
  by_cases h : 0 < F.path.length
  · obtain ⟨f,_,hf⟩ := X.drawing.drawn_path_arc _ h (subset_univ _)
    rw [← hf]
    exact isPreconnected_range f.continuous
  · rw [X.drawing.pathImage_eq_singleton_of_length_zero _ (by omega)]
    exact isPreconnected_singleton

/-- The reduced rail still hits the nested reduced rows in strict original
order. Its point contacts are exact, and crossing any deeper row requires
first crossing every enclosing row. -/
theorem quotient_positions_in_order (J : ∀ r : Fin a, X.QuotientRow r)
    {t : Fin s} (P : X.QuotientRail t) :
    ∃ position : Fin a → Fin (P.path.length+1),
      (∀ i, P.path.vertex (position i) ∈ (J i).row.cycle.vertexSet) ∧
      ∀ i k, i.val < k.val → (position i).val < (position k).val := by
  have hall (r : Fin a) : X.contactVertex r t ∈ P.path.vertexSet := X.contactVertex_rail r P
  let pos (r : Fin a) := Classical.choose (hall r)
  have hp (r : Fin a) : P.path.vertex (pos r) = X.contactVertex r t := Classical.choose_spec (hall r)
  have hrow (r : Fin a) : P.path.vertex (pos r) ∈ (J r).row.cycle.vertexSet :=
    (hp r).symm ▸ X.contactVertex_row t (J r)
  refine ⟨pos,hrow,?_⟩
  intro i j hij
  have ha := R.circles_at_least_two
  let first : Fin a := ⟨0,by omega⟩
  have hzero : (J first).row.disk.boundary = A.outer.boundary :=
    boundary_from_closed_eq (X.quotient_outer (J first) rfl)
  have hen (i : Fin a) : X.drawing.vertexPoint (P.path.vertex (pos i)) ∈ (J i).row.disk.boundary :=
    ((J i).row.mem_boundary_iff_vertex _).mpr (hrow i)
  have hs0 : P.path.start ∈ (J first).row.cycle.vertexSet := by
    apply ((J first).row.mem_boundary_iff_vertex _).mp
    rw [hzero]
    exact X.rail_start_boundary P
  have hp0 : pos first = 0 := by
    apply P.path.vertex_injective
    have hx : P.path.start ∈ (J first).row.cycle.vertexSet ∩ P.path.vertexSet :=
      ⟨hs0,⟨0,rfl⟩⟩
    rw [X.quotient_contact_graph (J first) P] at hx
    exact (hp first).trans (Set.mem_singleton_iff.mp hx).symm
  have hdij : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
  have hposne : pos i ≠ pos j := by
    intro h
    exact Set.disjoint_left.mp (X.quotient_rows_disjoint (J i) (J j) hdij) (hrow i) (h.symm ▸ hrow j)
  by_cases hf : i = first
  · rw [hf,hp0]
    exact Fin.pos_iff_ne_zero.mpr (fun h => hposne (hf.symm ▸ hp0.trans h.symm))
  · by_contra! hn
    have hlt : (pos j).val < (pos i).val := lt_of_le_of_ne hn (fun h => hposne (Fin.ext h.symm))
    obtain ⟨F⟩ := AnnularRailInterval.exists_of_le (P := P.path) (lo := 0) (hi := pos j) (by simp)
    have hAvoid : Disjoint (X.drawing.pathImage F.path) (J i).row.disk.boundary := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      have h : z ∈ X.drawing.cycleImage (J i).row.cycle ∩ X.drawing.pathImage P.path :=
        ⟨(J i).row.image_eq_boundary.symm ▸ hz',X.prefix_image_in_rail F hz⟩
      rw [X.quotient_contact_plane (J i) P] at h
      have hV : P.path.vertex (pos i) ∈ F.path.vertexSet :=
        (X.drawing.vertex_mem_pathImage_iff _ _).mp
          ((congrArg X.drawing.vertexPoint (hp i)).trans (Set.mem_singleton_iff.mp h).symm ▸ hz)
      exact (not_le_of_gt hlt) (F.index_of_vertex _ hV).2
    have hStart : X.drawing.vertexPoint P.path.start ∉ (J i).row.disk.closedDisk := by
      intro h'
      have hi : first.val < i.val := by
        change 0 < i.val
        exact Nat.pos_of_ne_zero (fun h => hf (Fin.ext h))
      have hh := X.quotient_row_nested hi (J first) (J i) h'
      have hB : X.drawing.vertexPoint P.path.start ∈ (J first).row.disk.boundary := by
        rw [hzero]; exact X.rail_start_boundary P
      rw [(J first).row.disk.boundary_eq_closed_sdiff_open] at hB
      exact hB.2 hh
    have hOut := (J i).row.disk.connected_avoids_boundary_outside _ (X.prefix_connected F) hAvoid
      ⟨_,Or.inl ⟨F.path.start,⟨0,rfl⟩,congrArg X.drawing.vertexPoint F.starts⟩,hStart⟩
    have hend : X.drawing.vertexPoint (P.path.vertex (pos j)) ∈ (J i).row.disk.openDisk := by
      have h := hen j
      rw [(J j).row.disk.boundary_eq_closed_sdiff_open] at h
      exact X.quotient_row_nested hij (J i) (J j) h.1
    have hclosed : (J i).row.disk.openDisk ⊆ (J i).row.disk.closedDisk := by
      rw [← (J i).row.disk.interior_closedDisk_eq_openDisk]
      exact interior_subset
    exact hOut (Or.inl ⟨F.path.finish,⟨Fin.last _,rfl⟩,congrArg X.drawing.vertexPoint F.finishes⟩)
      (hclosed hend)

/-- The complete actual point-contact quotient of the original drawn
railed band. No ordering, nesting, or row/rail support is supplied. -/
theorem exists_quotient_band (hs : 2 ≤ s) :
    ∃ (B : WeakRailedAnnulus X.annulus a s)
      (J : ∀ r : Fin a, X.QuotientRow r) (P : ∀ t : Fin s, X.QuotientRail t),
      (∀ r, B.circle r = (J r).row) ∧ (∀ t, B.rail t = (P t).path) ∧
      (∀ r t, (X.annulus.drawing.cycleImage (B.circle r).cycle ∩
        X.annulus.drawing.pathImage (B.rail t)) =
        {X.drawing.vertexPoint (X.contactVertex r t)}) := by
  let J (r : Fin a) := Classical.choice (X.exists_quotient_row r hs)
  let P (t : Fin s) := Classical.choice (X.exists_drawn_quotient_rail t)
  let B : WeakRailedAnnulus X.annulus a s :=
    { circles_at_least_two := R.circles_at_least_two
      circle := fun r => (J r).row
      outer_boundary := fun r h => X.quotient_outer (J r) h
      inner_boundary := fun r h => X.quotient_inner (J r) h
      nested := fun r t h => X.quotient_row_nested h (J r) (J t)
      circle_vertices_disjoint := fun r t h => X.quotient_rows_disjoint (J r) (J t) h
      circles_in_annulus := by
        intro r z hz
        change z ∈ X.drawing.cycleImage (J r).row.cycle at hz
        rw [(J r).row.image_eq_boundary,← (J r).boundary] at hz
        obtain ⟨w,hw,rfl⟩ := hz
        exact X.map_closedRegion (R.circles_in_annulus r ((R.circle r).image_eq_boundary.symm ▸ hw))
      rail := fun t => (P t).path
      rail_nontrivial := fun t => X.quotient_rail_pos (P t)
      rail_edges_local := fun _ => subset_univ _
      rail_in_annulus := by
        intro t z hz
        change z ∈ X.drawing.pathImage (P t).path at hz
        rw [(P t).image] at hz
        obtain ⟨w,hw,rfl⟩ := hz
        exact X.map_closedRegion (R.rail_in_annulus t hw)
      rails_disjoint := fun r t h => X.quotient_rails_disjoint (P r) (P t) h
      start_on_outer := fun t => X.rail_start_boundary (P t)
      finish_on_inner := fun t => X.rail_finish_boundary (P t)
      circle_rail_connected := by
        intro r t
        change IsConnected (X.drawing.cycleImage (J r).row.cycle ∩ X.drawing.pathImage (P t).path)
        rw [X.quotient_contact_plane (J r) (P t)]
        exact isConnected_singleton
      circles_met_in_order := fun t => X.quotient_positions_in_order J (P t) }
  exact ⟨B,J,P,fun _ => rfl,fun _ => rfl,fun r t => X.quotient_contact_plane (J r) (P t)⟩

#print axioms exists_quotient_band
#print axioms quotient_positions_in_order
end
end Q23.Repair.GridContactCollapse
