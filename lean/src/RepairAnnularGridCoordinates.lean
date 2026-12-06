import RepairAnnularPointGrid
import RepairAnnularSlitSubdivision

open Set
namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph}

/-- Coherent cyclic contact coordinates on the contracted grid. Each row
starts at its contact with column 0. Rail boundary contacts are actual
endpoints. The geometric proof of coherence from an annulus is separate. -/
structure AnnularGridCoordinates {n : ℕ} (A : AnnularPointGrid G n) where
  rowIndex : (r : Fin (2*n+2)) → Fin (2*n+2) → Fin (A.row r).length
  rowPoint : ∀ r t, (A.row r).vertex (rowIndex r t) = A.point r t
  rowZero : ∀ r, (rowIndex r 0).val = 0
  rowStrict : ∀ r, StrictMono (rowIndex r)
  railZero : ∀ t, A.contact 0 t = 0
  railLast : ∀ t, A.contact (Fin.last (2*n+1)) t = Fin.last (A.rail t).length

private theorem grid_distance (L : ℕ) (a b : Fin L) :
    cycleForwardDistance L a b = if a.val ≤ b.val then b.val-a.val else b.val+L-a.val := by
  unfold cycleForwardDistance
  have ha := a.isLt
  have hb := b.isLt
  split
  · rename_i h
    rw [show b.val+L-a.val = b.val-a.val+L by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

private theorem greatest_contact_below {w L : ℕ} (f : Fin w → Fin L)
    (wpos : 0 < w) (hzero : (f ⟨0,wpos⟩).val = 0) (j : ℕ) :
    ∃ t : Fin w, (f t).val ≤ j ∧
      ∀ u : Fin w, t.val < u.val → j < (f u).val := by
  classical
  let F := Finset.univ.filter (fun t : Fin w => (f t).val ≤ j)
  have hF : F.Nonempty := ⟨⟨0,wpos⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hzero]; omega⟩⟩
  let t := F.max' hF
  refine ⟨t,(Finset.mem_filter.mp (F.max'_mem hF)).2,?_⟩
  intro u h
  by_contra! h'
  exact Nat.not_le_of_lt h (F.le_max' u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))

/-- The actual consecutive arcs subdividing one original circle. -/
structure GridRowSegments (C : GraphCycle G) (w : ℕ) (f : Fin w → Fin C.length) where
  path : Fin w → GraphPath G
  starts : ∀ t, (path t).start = C.vertex (f t)
  finishes : ∀ t, (path t).finish = C.vertex (f ⟨(t.val+1)%w,Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩)
  vertices : ∀ t, (path t).vertexSet ⊆ C.vertexSet
  edges : ∀ t, (path t).edgeSet ⊆ C.edgeSet
  edges_cover : C.edgeSet = ⋃ t, (path t).edgeSet
  interior_no_contact : ∀ t u, C.vertex (f u) ∉ segmentInterior (path t)
  interiors_disjoint : ∀ t u, t ≠ u → Disjoint (segmentInterior (path t)) (segmentInterior (path u))

/-- Split all the edges of the physical circle, including the wrap-around
arc, according to its actual cyclically ordered contact indices. -/
theorem grid_row_segments (C : GraphCycle G) (w : ℕ) (f : Fin w → Fin C.length)
    (hw : 2 ≤ w) (hmono : StrictMono f) (hzero : (f ⟨0,by omega⟩).val = 0) :
    Nonempty (GridRowSegments C w f) := by
  classical
  let nx (t : Fin w) : Fin w := ⟨(t.val+1)%w,Nat.mod_lt _ (by omega)⟩
  have hnx (t) : t ≠ nx t := by
    intro he
    have h := congrArg Fin.val he
    change t.val = (t.val+1)%w at h
    by_cases hh : t.val+1 < w
    · rw [Nat.mod_eq_of_lt hh] at h
      omega
    · rw [show t.val+1 = w by have := t.isLt; omega,Nat.mod_self] at h
      omega
  choose P hlen hpos hstart hfinish hPV hPE using
    fun t => graphCycle_forward_arc C (f t) (f (nx t)) (fun e => hnx t (hmono.injective e))
  have hv (t) : (P t).vertexSet ⊆ C.vertexSet := by
    rw [hPV]
    rintro _ ⟨i,rfl,_⟩
    exact ⟨i,rfl⟩
  have he (t) : (P t).edgeSet ⊆ C.edgeSet := by
    rw [hPE]
    rintro _ ⟨i,rfl,_⟩
    exact ⟨i,rfl⟩
  have hN (j : Fin w) : (j.val+1)%w =
      if j.val+1 < w then j.val+1 else 0 := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [show j.val+1 = w by have := j.isLt; omega,Nat.mod_self]
  have hLT (t : Fin w) (ht : t.val+1 < w) : (f t).val < (f (nx t)).val := by
    apply hmono
    change t.val < (t.val+1)%w
    rw [Nat.mod_eq_of_lt ht]
    omega
  have hWrap (t : Fin w) (ht : ¬ t.val+1 < w) : (f (nx t)).val = 0 := by
    have hh : nx t = ⟨0,by omega⟩ := Fin.ext (by change (t.val+1)%w = 0; rw [hN,if_neg ht])
    rw [hh]
    exact hzero
  have hWrapPos (t : Fin w) (ht : ¬ t.val+1 < w) : 0 < (f t).val := by
    have h : (f ⟨0,by omega⟩).val < (f t).val := hmono (by change 0 < t.val; omega)
    rwa [hzero] at h
  have hVshape (t : Fin w) (i : Fin C.length) :
      cycleForwardDistance C.length (f t) i ≤ cycleForwardDistance C.length (f t) (f (nx t)) ↔
      if t.val + 1 < w then (f t).val ≤ i.val ∧ i.val ≤ (f (nx t)).val
      else (f t).val ≤ i.val ∨ i.val = 0 := by
    have hiL := i.isLt
    have htL := (f t).isLt
    have hnxL := (f (nx t)).isLt
    rw [grid_distance,grid_distance]
    by_cases h : t.val+1 < w
    · have he := hLT t h
      rw [if_pos h,if_pos he.le]
      split <;> omega
    · have he := hWrap t h
      have hp := hWrapPos t h
      rw [he,if_neg h,if_neg (Nat.not_le_of_lt hp)]
      split <;> omega
  have hEshape (t : Fin w) (i : Fin C.length) :
      cycleForwardDistance C.length (f t) i < cycleForwardDistance C.length (f t) (f (nx t)) ↔
      if t.val + 1 < w then (f t).val ≤ i.val ∧ i.val < (f (nx t)).val
      else (f t).val ≤ i.val := by
    have hiL := i.isLt
    have htL := (f t).isLt
    have hnxL := (f (nx t)).isLt
    rw [grid_distance,grid_distance]
    by_cases h : t.val+1 < w
    · have he := hLT t h
      rw [if_pos h,if_pos he.le]
      split <;> omega
    · have he := hWrap t h
      have hp := hWrapPos t h
      rw [he,if_neg h,if_neg (Nat.not_le_of_lt hp)]
      split <;> omega
  have hInterior (t : Fin w) (i : Fin C.length) (h : C.vertex i ∈ segmentInterior (P t)) :
      (f t).val < i.val ∧ (t.val+1 < w → i.val < (f (nx t)).val) := by
    have hv : C.vertex i ∈ (P t).vertexSet := h.1
    rw [hPV] at hv
    obtain ⟨j,hj,hj'⟩ := hv
    rw [← C.vertex_injective hj] at hj'
    have ht : i ≠ f t := fun e => h.2 (Or.inl ((congrArg C.vertex e).trans (hstart t).symm))
    have hu : i ≠ f (nx t) := fun e => h.2 (Or.inr ((congrArg C.vertex e).trans (hfinish t).symm))
    have ht' : i.val ≠ (f t).val := fun e => ht (Fin.ext e)
    have hu' : i.val ≠ (f (nx t)).val := fun e => hu (Fin.ext e)
    have hV := (hVshape t i).mp hj'
    by_cases hh : t.val+1 < w
    · rw [if_pos hh] at hV
      exact ⟨by omega,fun _ => by omega⟩
    · rw [if_neg hh] at hV
      have he := hWrap t hh
      exact ⟨by omega,fun h => (hh h).elim⟩
  refine ⟨⟨P,hstart,hfinish,hv,he,?_,?_,?_⟩⟩
  · ext e
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨t,ht,hnext⟩ := greatest_contact_below f (by omega) hzero i.val
      refine Set.mem_iUnion.mpr ⟨t,?_⟩
      rw [hPE]
      refine ⟨i,rfl,(hEshape t i).mpr ?_⟩
      by_cases h : t.val+1 < w
      · rw [if_pos h]
        refine ⟨ht,hnext (nx t) ?_⟩
        change t.val < (t.val+1)%w
        rw [Nat.mod_eq_of_lt h]
        omega
      · rwa [if_neg h]
    · intro h
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
      exact he t ht
  · intro t u h
    have hi := hInterior t (f u) h
    have ht : t < u := hmono.lt_iff_lt.mp hi.1
    have hnext : t.val+1 < w := by have := u.isLt; exact lt_of_le_of_lt ht this
    have he : (nx t).val ≤ u.val := by
      change (t.val+1)%w ≤ u.val
      rw [Nat.mod_eq_of_lt hnext]
      exact ht
    exact Nat.not_lt_of_ge (hmono.monotone he) (hi.2 hnext)
  · intro t u hne
    refine Set.disjoint_left.mpr ?_
    intro v ht hu
    obtain ⟨i,rfl⟩ := hv t ht.1
    have ht := hInterior t i ht
    have hu := hInterior u i hu
    have order {a b : Fin w} (hab : a < b)
        (hl : (f b).val < i.val) (hr : a.val+1 < w → i.val < (f (nx a)).val) : False := by
      have hn : a.val+1 < w := lt_of_le_of_lt hab b.isLt
      have he : (nx a).val ≤ b.val := by
        change (a.val+1)%w ≤ b.val
        rw [Nat.mod_eq_of_lt hn]
        exact hab
      exact Nat.not_lt_of_ge (hmono.monotone he) (hl.trans (hr hn))
    rcases lt_or_gt_of_ne hne with h | h
    · exact order h hu.1 ht.2
    · exact order h ht.1 hu.2

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.grid_row_segments

namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph}

/-- Genuine intervals between all consecutive marked rail contacts. -/
structure GridRailSegments (R : GraphPath G) (w : ℕ) (f : Fin (w+1) → Fin (R.length+1)) where
  path : Fin w → GraphPath G
  starts : ∀ t, (path t).start = R.vertex (f t.castSucc)
  finishes : ∀ t, (path t).finish = R.vertex (f t.succ)
  vertices : ∀ t, (path t).vertexSet ⊆ R.vertexSet
  edges : ∀ t, (path t).edgeSet ⊆ R.edgeSet
  edges_cover : R.edgeSet = ⋃ t, (path t).edgeSet
  interior_no_contact : ∀ t u, R.vertex (f u) ∉ segmentInterior (path t)
  interiors_disjoint : ∀ t u, t ≠ u → Disjoint (segmentInterior (path t)) (segmentInterior (path u))

theorem grid_rail_segments (R : GraphPath G) (w : ℕ) (f : Fin (w+1) → Fin (R.length+1))
    (hf : StrictMono f) (hzero : f 0 = 0) (hlast : f (Fin.last w) = Fin.last R.length) :
    Nonempty (GridRailSegments R w f) := by
  classical
  have hh (t : Fin w) : Nonempty (AnnularRailInterval R (f t.castSucc) (f t.succ)) :=
    AnnularRailInterval.exists_of_le (hf.monotone (Nat.le_succ _))
  let P (t : Fin w) := Classical.choice (hh t)
  have hInside (t : Fin w) (i : Fin (R.length+1)) (hi : R.vertex i ∈ segmentInterior (P t).path) :
      (f t.castSucc).val < i.val ∧ i.val < (f t.succ).val := by
    have H := (P t).index_of_vertex i hi.1
    have hs : i ≠ f t.castSucc := fun he => hi.2 (Or.inl ((congrArg R.vertex he).trans (P t).starts.symm))
    have ht : i ≠ f t.succ := fun he => hi.2 (Or.inr ((congrArg R.vertex he).trans (P t).finishes.symm))
    exact ⟨lt_of_le_of_ne H.1 (fun h => hs (Fin.ext h.symm)),
      lt_of_le_of_ne H.2 (fun h => ht (Fin.ext h))⟩
  refine ⟨⟨fun t => (P t).path,fun t => (P t).starts,fun t => (P t).finishes,
    fun t => (P t).vertex_subset,fun t => (P t).edge_subset,?_,?_,?_⟩⟩
  · ext e
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨t,ht,ht'⟩ := greatest_contact_below f (by omega) (by simp [hzero]) i.val
      have htw : t.val < w := by
        by_contra! hh
        have he : t = Fin.last w := Fin.ext (by have := t.isLt; simp; omega)
        rw [he,hlast] at ht
        have hi := i.isLt
        change R.length ≤ i.val at ht
        omega
      let a : Fin w := ⟨t.val,htw⟩
      have he : a.castSucc = t := Fin.ext rfl
      have hu : i.val < (f a.succ).val := ht' a.succ (Nat.lt_succ_self _)
      refine Set.mem_iUnion.mpr ⟨a,?_⟩
      rw [(P a).edges,he]
      exact ⟨i,ht,hu,rfl⟩
    · intro h
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
      exact (P t).edge_subset ht
  · intro t u h
    have H := hInside t (f u) h
    have h₁ : t.castSucc < u := hf.lt_iff_lt.mp H.1
    have h₂ : u < t.succ := hf.lt_iff_lt.mp H.2
    change t.val < u.val at h₁
    change u.val < t.val+1 at h₂
    omega
  · intro t u hne
    refine Set.disjoint_left.mpr ?_
    intro v ht hu
    obtain ⟨i,rfl⟩ := (P t).vertex_subset ht.1
    have ht := hInside t i ht
    have hu := hInside u i hu
    rcases lt_or_gt_of_ne hne with h | h
    · have he : t.succ ≤ u.castSucc := by change t.val+1 ≤ u.val; exact h
      exact not_lt_of_ge (hf.monotone he) (hu.1.trans ht.2)
    · have he : u.succ ≤ t.castSucc := by change u.val+1 ≤ t.val; exact h
      exact not_lt_of_ge (hf.monotone he) (ht.1.trans hu.2)

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.grid_rail_segments

namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph}

namespace AnnularGridCoordinates
variable {n : ℕ} {A : AnnularPointGrid G n}

/-- The canonical coordinate-to-contact map into original graph vertices. -/
def core (A : AnnularPointGrid G n) : Fin (2*n+2) × Fin (2*n+2) ↪ G.Vertex :=
  ⟨fun p => A.point p.1 p.2,by
    intro p q h
    change A.point p.1 p.2 = A.point q.1 q.2 at h
    have h₁ : p.1 = q.1 := by
      by_contra hn
      exact Set.disjoint_left.mp (A.rows_disjoint _ _ hn) (A.point_row p.1 p.2)
        (h.symm ▸ A.point_row q.1 q.2)
    have h₂ : p.2 = q.2 := by
      by_contra hn
      exact Set.disjoint_left.mp (A.rails_disjoint _ _ hn) (A.point_rail p.1 p.2)
        (h.symm ▸ A.point_rail q.1 q.2)
    exact Prod.ext h₁ h₂⟩

/-- Actual coordinate certificate for arbitrary subdivisions of every row
and rail. Its strict edge set is exactly the literal edge set used by
point-grid Menger, including the closing arc of each row. -/
theorem cylinder_subdivision (D : AnnularGridCoordinates A) :
    ∃ B : CylinderSubdivision G (2*n+2) (2*n+2),
      B.core = core A ∧ B.strictEdges = A.edgeSupport := by
  classical
  let w := 2*n+2
  let next (t : Fin w) : Fin w := ⟨(t.val+1)%w,Nat.mod_lt _ (by dsimp [w]; omega)⟩
  obtain ⟨H⟩ : Nonempty (∀ r : Fin w, GridRowSegments (A.row r) w (D.rowIndex r)) :=
    ⟨fun r => Classical.choice (grid_row_segments (A.row r) w (D.rowIndex r)
      (by dsimp [w]; omega) (D.rowStrict r) (D.rowZero r))⟩
  obtain ⟨V⟩ : Nonempty (∀ t : Fin w, GridRailSegments (A.rail t) (2*n+1) (fun r => A.contact r t)) :=
    ⟨fun t => Classical.choice (grid_rail_segments (A.rail t) (2*n+1) (fun r => A.contact r t)
      (fun i j h => A.contact_order i j t h) (D.railZero t) (D.railLast t))⟩
  let I := (Fin w × Fin w) ⊕ (Fin (2*n+1) × Fin w)
  let first : I → Fin w × Fin w :=
    Sum.elim id (fun (p : Fin (2*n+1) × Fin w) => (p.1.castSucc,p.2))
  let last : I → Fin w × Fin w :=
    Sum.elim (fun (p : Fin w × Fin w) => (p.1,next p.2))
      (fun (p : Fin (2*n+1) × Fin w) => (p.1.succ,p.2))
  let paths : I → GraphPath G := Sum.elim (fun p => (H p.1).path p.2) (fun p => (V p.2).path p.1)
  have hHcore (r t : Fin w) (u : Fin w × Fin w) :
      core A u ∉ segmentInterior ((H r).path t) := by
    intro h
    by_cases hu : u.1 = r
    · have he : core A u = (A.row r).vertex (D.rowIndex r u.2) := by
        change A.point u.1 u.2 = _
        rw [hu,D.rowPoint]
      exact (H r).interior_no_contact t u.2 (he ▸ h)
    · exact Set.disjoint_left.mp (A.rows_disjoint _ _ hu) (A.point_row u.1 u.2) ((H r).vertices _ h.1)
  have hVcore (r : Fin (2*n+1)) (t : Fin w) (u : Fin w × Fin w) :
      core A u ∉ segmentInterior ((V t).path r) := by
    intro h
    by_cases hu : u.2 = t
    · have he : core A u = (A.rail t).vertex (A.contact u.1 t) := by
        change A.point u.1 u.2 = _
        rw [hu]
        rfl
      exact (V t).interior_no_contact r u.1 (he ▸ h)
    · exact Set.disjoint_left.mp (A.rails_disjoint _ _ hu) (A.point_rail u.1 u.2) ((V t).vertices _ h.1)
  have hHV (r t : Fin w) (r' : Fin (2*n+1)) (t' : Fin w) :
      Disjoint (segmentInterior ((H r).path t)) (segmentInterior ((V t').path r')) := by
    refine Set.disjoint_left.mpr ?_
    intro v hv hv'
    have he := A.row_rail_unique r t' ((H r).vertices _ hv.1) ((V t').vertices _ hv'.1)
    apply hHcore r t (r,t')
    change A.point r t' ∈ segmentInterior ((H r).path t)
    rwa [← he]
  let B : CylinderSubdivision G w w :=
    { core := core A
      Segment := I
      first := first
      last := last
      adjacency := by
        intro j
        cases j with
        | inl p => exact Or.inl ⟨rfl,Or.inl rfl⟩
        | inr p => exact Or.inr ⟨rfl,Or.inl rfl⟩
      path := paths
      starts := by
        intro j
        cases j with
        | inl p => exact ((H p.1).starts p.2).trans (D.rowPoint p.1 p.2)
        | inr p => exact (V p.2).starts p.1
      finishes := by
        intro j
        cases j with
        | inl p => exact ((H p.1).finishes p.2).trans (D.rowPoint p.1 (next p.2))
        | inr p => exact (V p.2).finishes p.1
      interior_not_core := by
        intro j u
        cases j with
        | inl p => exact hHcore p.1 p.2 u
        | inr p => exact hVcore p.1 p.2 u
      interiors_disjoint := by
        intro j l h
        cases j with
        | inl p =>
          cases l with
          | inl q =>
            rcases p with ⟨r,t⟩
            rcases q with ⟨r',t'⟩
            by_cases hr : r = r'
            · subst r'
              exact (H r).interiors_disjoint t t' (fun et => h (congrArg Sum.inl (Prod.ext rfl et)))
            · exact Disjoint.mono (fun _ hv => (H r).vertices t hv.1)
                (fun _ hv => (H r').vertices t' hv.1) (A.rows_disjoint _ _ hr)
          | inr q => exact hHV p.1 p.2 q.1 q.2
        | inr p =>
          cases l with
          | inl q => exact (hHV q.1 q.2 p.1 p.2).symm
          | inr q =>
            rcases p with ⟨r,t⟩
            rcases q with ⟨r',t'⟩
            by_cases ht : t = t'
            · subst t'
              exact (V t).interiors_disjoint r r' (fun er => h (congrArg Sum.inr (Prod.ext er rfl)))
            · exact Disjoint.mono (fun _ hv => (V t).vertices r hv.1)
                (fun _ hv => (V t').vertices r' hv.1) (A.rails_disjoint _ _ ht) }
  refine ⟨B,rfl,?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp he
    cases j with
    | inl p => exact Or.inl (Set.mem_iUnion.mpr ⟨p.1,(H p.1).edges p.2 hj⟩)
    | inr p => exact Or.inr (Set.mem_iUnion.mpr ⟨p.2,(V p.2).edges p.1 hj⟩)
  · rintro (h | h)
    · obtain ⟨r,hr⟩ := Set.mem_iUnion.mp h
      rw [(H r).edges_cover] at hr
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hr
      exact Set.mem_iUnion.mpr ⟨Sum.inl (r,t),ht⟩
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
      rw [(V t).edges_cover] at ht
      obtain ⟨r,hr⟩ := Set.mem_iUnion.mp ht
      exact Set.mem_iUnion.mpr ⟨Sum.inr (r,t),hr⟩

end AnnularGridCoordinates
end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.AnnularGridCoordinates.cylinder_subdivision

namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph} {n : ℕ} {A : AnnularPointGrid G n}

namespace AnnularGridCoordinates

/-- End-to-end order recovery for actual paths in the coherently labelled
point-contact grid. The pin deletion premise refers to its real original
vertex support. Arbitrary nontrivial subdivisions remain present in all
rows and rails; the proof constructs and uses their canonical coordinates. -/
theorem point_grid_pin_forces_pairing (D : AnnularGridCoordinates A)
    (k : Fin (2*n+2)) (h : ℕ) (hh₀ : 0 < h) (hh₁ : h < 2*n+2-1)
    {r : ℕ} (pin : GraphPath G)
    (hKilled : ∀ w : Fin (2*n+2) × Fin (2*n+2), ¬survives h k.val w →
      core A w ∈ pin.vertexSet)
    (x y : Fin r → Fin (2*n+2)) (out : Fin r ≃ Fin r)
    (P : Fin r → GraphPath G)
    (hP : ∀ i, (P i).start = A.point 0 (x i) ∧
      (P i).finish = A.point (Fin.last (2*n+1)) (y (out i)) ∧
      (P i).edgeSet ⊆ A.edgeSupport ∧ Disjoint (P i).vertexSet pin.vertexSet)
    (hx : StrictMono (fun i => (x i).val))
    (hy : StrictMono (fun i => cycleForwardDistance (2*n+2) k (y i)))
    (hD : ∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) :
    ∀ i, out i = i := by
  obtain ⟨B,hcore,hEdges⟩ := D.cylinder_subdivision
  let a (i : Fin r) : Fin (2*n+2) × Fin (2*n+2) := (0,x i)
  let b (i : Fin r) : Fin (2*n+2) × Fin (2*n+2) := (Fin.last (2*n+1),y i)
  apply B.pin_forces_pairing (by omega) k h hh₀ hh₁ pin _ a b out P _ _ _ hx hy hD
  · simpa only [hcore] using hKilled
  · intro i
    rw [hcore,hEdges]
    exact hP i
  · intro i
    rfl
  · intro i
    change 2*n+1 = 2*n+2-1
    omega

end AnnularGridCoordinates
end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.AnnularGridCoordinates.point_grid_pin_forces_pairing
