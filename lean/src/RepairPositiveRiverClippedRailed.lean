import RepairPositiveRiverClippedRows

open Set
namespace Q23.Repair

private def clippedRowIndex {a : ℕ} (c d : Fin a) (k : Fin (d.val-c.val+1)) : Fin a :=
  ⟨c.val+k.val, by have := d.isLt; have := k.isLt; omega⟩

/-- A system of genuine clipped rails in the annular band from rows c to d.
The endpoints are exactly the last c and the first d contacts. -/
theorem positiveRiver_clipped_railed_exists {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : RailedAnnulus A a s)
    (c d : Fin a) (hc : c.val < d.val)
    (hO : (R.circle c).disk.closedDisk ⊆ A.outer.closedDisk)
    (hI : A.inner.closedDisk ⊆ (R.circle d).disk.closedDisk) :
    let A' := A.between_cycles (R.circle c) (R.circle d) (R.nested c d hc) hO hI
    ∃ Q : RailedAnnulus A' (d.val-c.val+1) s,
      (∀ k, (Q.circle k).cycle = (R.circle (clippedRowIndex c d k)).cycle) ∧
      ∀ j, ∃ X : PositiveRiverClippedRail R j c d, Q.rail j = X.P := by
  classical
  let A' := A.between_cycles (R.circle c) (R.circle d) (R.nested c d hc) hO hI
  let n := d.val-c.val+1
  let e := clippedRowIndex c d
  let row (k : Fin n) : EmbeddedJordanCycle A'.drawing :=
    (R.circle (e k)).restrictClosedAnnulus _ _ (positiveRiver_clipped_row_boundary R c d (e k)
      (by dsimp [e,clippedRowIndex]; omega)
      (by have := k.isLt; dsimp [n,e,clippedRowIndex] at *; omega))
  let X (j : Fin s) := Classical.choice (positiveRiver_clipped_rail_exists R j c d hc)
  have he0 (k : Fin n) (h : k.val = 0) : e k = c :=
    Fin.ext (by dsimp [e,clippedRowIndex]; omega)
  have heLast (k : Fin n) (h : k.val+1 = n) : e k = d :=
    Fin.ext (by dsimp [n,e,clippedRowIndex] at *; omega)
  have hPhysical (j : Fin s) : A'.drawing.pathImage (X j).P =
      A.drawing.pathImage (X j).P := (X j).pathImage_restrict
  have hrimO (k : Fin n) (j : Fin s) (h : k.val = 0) :
      A'.drawing.cycleImage (row k).cycle ∩ A'.drawing.pathImage (X j).P =
        {A'.drawing.vertexPoint (X j).P.start} := by
    rw [hPhysical j, (row k).image_eq_boundary]
    change (R.circle (e k)).disk.boundary ∩ A.drawing.pathImage (X j).P = _
    rw [he0 k h, ← (R.circle c).image_eq_boundary]
    exact (X j).outer_contact hc
  have hrimI (k : Fin n) (j : Fin s) (h : k.val+1 = n) :
      A'.drawing.cycleImage (row k).cycle ∩ A'.drawing.pathImage (X j).P =
        {A'.drawing.vertexPoint (X j).P.finish} := by
    change A'.drawing.cycleImage (row k).cycle ∩ A'.drawing.pathImage (X j).P = _
    rw [hPhysical j, (row k).image_eq_boundary]
    change (R.circle (e k)).disk.boundary ∩ A.drawing.pathImage (X j).P = _
    rw [heLast k h, ← (R.circle d).image_eq_boundary]
    exact (X j).inner_contact hc
  let W : WeakRailedAnnulus A' n s :=
    { circles_at_least_two := by dsimp [n]; omega
      circle := row
      outer_boundary := fun k h => by
        change (R.circle (e k)).disk.closedDisk = (R.circle c).disk.closedDisk
        rw [he0 k h]
      inner_boundary := fun k h => by
        change (R.circle (e k)).disk.closedDisk = (R.circle d).disk.closedDisk
        rw [heLast k h]
      nested := fun k l h => R.nested (e k) (e l) (by dsimp [e,clippedRowIndex]; omega)
      circle_vertices_disjoint := fun k l h => R.circle_vertices_disjoint (e k) (e l) (by
        intro he; apply h; apply Fin.ext
        have hh := congrArg Fin.val he
        dsimp [e,clippedRowIndex] at hh
        omega)
      circles_in_annulus := fun k => by
        rw [(row k).image_eq_boundary]
        exact positiveRiver_clipped_row_boundary R c d (e k)
          (by dsimp [e,clippedRowIndex]; omega)
          (by have := k.isLt; dsimp [n,e,clippedRowIndex] at *; omega)
      rail := fun j => (X j).P
      rail_nontrivial := fun j => by
        rw [(X j).length_eq]; have := (X j).lo_lt_hi; omega
      rail_edges_local := fun j => (X j).edges_local
      rail_in_annulus := fun j => by rw [hPhysical j]; exact (X j).path_inside
      rails_disjoint := fun i j hij => (R.rails_disjoint i j hij).mono
        (fun v hv => by rw [(X i).vertices] at hv; obtain ⟨k,_,_,rfl⟩ := hv; exact ⟨k,rfl⟩)
        (fun v hv => by rw [(X j).vertices] at hv; obtain ⟨k,_,_,rfl⟩ := hv; exact ⟨k,rfl⟩)
      start_on_outer := fun j => (R.circle c).mem_boundary_iff_vertex _ |>.mpr
        ((X j).start_eq.symm ▸ (X j).lo_to_c)
      finish_on_inner := fun j => (R.circle d).mem_boundary_iff_vertex _ |>.mpr
        ((X j).finish_eq.symm ▸ (X j).hi_to_d)
      circle_rail_connected := fun k j => by
        by_cases h0 : k.val = 0
        · rw [hrimO k j h0]; exact isConnected_singleton
        by_cases hl : k.val+1 = n
        · rw [hrimI k j hl]; exact isConnected_singleton
        rw [hPhysical j, (row k).image_eq_boundary]
        change IsConnected ((R.circle (e k)).disk.boundary ∩ A.drawing.pathImage (X j).P)
        rw [← (R.circle (e k)).image_eq_boundary, (X j).inner_contacts (e k)]
        · exact R.circle_rail_connected (e k) j
        · dsimp [e,clippedRowIndex]; omega
        · have := k.isLt; dsimp [n,e,clippedRowIndex] at *; omega
      circles_met_in_order := fun j => by
        have hpos (k : Fin n) : ∃ pos : Fin ((X j).P.length+1),
            (X j).P.vertex pos ∈ (row k).cycle.vertexSet := by
          by_cases h0 : k.val = 0
          · refine ⟨0, ?_⟩
            change (X j).P.start ∈ (R.circle (e k)).cycle.vertexSet
            rw [he0 k h0, (X j).start_eq]
            exact (X j).lo_to_c
          by_cases hl : k.val+1 = n
          · refine ⟨Fin.last _, ?_⟩
            change (X j).P.finish ∈ (R.circle (e k)).cycle.vertexSet
            rw [heLast k hl, (X j).finish_eq]
            exact (X j).hi_to_d
          obtain ⟨Z⟩ := R.toWeakRailedAnnulus.physical_contact_exists (e k) j
          have hk0 : c.val < (e k).val := by dsimp [e,clippedRowIndex]; omega
          have hkl : (e k).val < d.val := by have := k.isLt; dsimp [e,n,clippedRowIndex] at *; omega
          have hleft := R.toWeakRailedAnnulus.contact_indices_lt c (e k) hk0 j
            (X j).lo Z.lo (X j).lo_to_c Z.lo_row
          have hright := R.toWeakRailedAnnulus.contact_indices_lt (e k) d hkl j
            Z.lo (X j).hi Z.lo_row (X j).hi_to_d
          have hmem : (R.rail j).vertex Z.lo ∈ (X j).P.vertexSet := by
            rw [(X j).vertices]; exact ⟨Z.lo,hleft.le,hright.le,rfl⟩
          obtain ⟨p,hp⟩ := hmem
          exact ⟨p,hp.symm ▸ Z.lo_row⟩
        choose pos hpos using hpos
        refine ⟨pos,hpos,?_⟩
        intro k l hkl
        obtain ⟨t,ht,hvt⟩ := (X j).vertex_aligned (pos k)
        obtain ⟨u,hu,hvu⟩ := (X j).vertex_aligned (pos l)
        have hp := R.toWeakRailedAnnulus.contact_indices_lt (e k) (e l)
          (by dsimp [e,clippedRowIndex]; omega) j t u
          (hvt ▸ hpos k) (hvu ▸ hpos l)
        omega }
  exact ⟨⟨W,hrimO,hrimI⟩,fun _ => rfl,fun j => ⟨X j,rfl⟩⟩

end Q23.Repair
#print axioms Q23.Repair.positiveRiver_clipped_railed_exists
