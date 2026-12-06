import RepairHarrisCommonExitFirstOuterCut

open Set
namespace Q23.RepairPercolation.Harris

private theorem finite_points_inside_common_circle (n : ℕ) {P : Set ExitPlane}
    (finite : P.Finite) :
    ∃ m : ℕ, exitRadius n < exitRadius m ∧ P ⊆ outerStrictDisc (exitRadius m) := by
  obtain ⟨B,hB⟩ := (finite.image (fun p => p.1^2+p.2^2)).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_gt (max (exitRadius n) (max B 1))
  have h₁ : 1 < (m : ℝ) := (le_max_right B 1).trans_lt ((le_max_right _ _).trans_lt hm)
  have h₂ : B < (m : ℝ) := (le_max_left B 1).trans_lt ((le_max_right _ _).trans_lt hm)
  have hr : (m : ℝ) < exitRadius m := by unfold exitRadius; linarith
  have hs : exitRadius m ≤ (exitRadius m)^2 := by
    have h : 1 ≤ exitRadius m := (h₁.trans hr).le
    simpa [pow_two] using mul_le_mul_of_nonneg_right h (show 0 ≤ exitRadius m by linarith)
  refine ⟨m, ((le_max_left _ _).trans_lt hm).trans hr, fun p hp => ?_⟩
  have hq : p.1^2+p.2^2 ≤ B := hB ⟨p,hp,rfl⟩
  exact hq.trans_lt ((h₂.trans hr).trans_le hs)

private theorem OpenTraceWalk.inside_of_vertices_inside
    {d : Bool} {ω : Environment} {R : ℝ} (p : OpenTraceWalk d ω)
    (h : ∀ i, exitPoint d (p.vertices i) ∈ outerStrictDisc R) :
    p.carrier ⊆ outerStrictDisc R := by
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact outer_segment_inside (h i.castSucc) (h i.succ) hi

/-- Take the common generic circle after finding the actual named open
connectors, and clip each given witness at its first contact. -/
theorem actual_named_outer_cut_construction : NamedOuterCutConstruction := by
  intro n ω w pr hu hd
  obtain ⟨p,q,hp₀,hp₁,hq₀,hq₁⟩ := w.open_tip_connectors hu hd
  let P : Set ExitPlane := range (fun i => exitPoint false (p.vertices i)) ∪
    (range (fun i => exitPoint true (q.vertices i)) ∪ {w.west.point,w.north.point,w.east.point,w.south.point})
  have hf : P.Finite := (finite_range _).union ((finite_range _).union
    ((((finite_singleton _).insert _).insert _).insert _))
  obtain ⟨m,hm,H⟩ := finite_points_inside_common_circle n hf
  have pverts (i) : exitPoint false (p.vertices i) ∈ outerStrictDisc (exitRadius m) :=
    H (Or.inl ⟨i,rfl⟩)
  have qverts (i) : exitPoint true (q.vertices i) ∈ outerStrictDisc (exitRadius m) :=
    H (Or.inr (Or.inl ⟨i,rfl⟩))
  have hwp : w.west.point ∈ outerStrictDisc (exitRadius m) := H (Or.inr (Or.inr (by simp)))
  have hnp : w.north.point ∈ outerStrictDisc (exitRadius m) := H (Or.inr (Or.inr (by simp)))
  have hep : w.east.point ∈ outerStrictDisc (exitRadius m) := H (Or.inr (Or.inr (by simp)))
  have hsp : w.south.point ∈ outerStrictDisc (exitRadius m) := H (Or.inr (Or.inr (by simp)))
  obtain ⟨cw⟩ := w.west.exists_first_outer_cut pr.1 m hwp (hp₀ ▸ pverts 0)
  obtain ⟨cn⟩ := w.north.exists_first_outer_cut pr.2.1 m hnp (hq₀ ▸ qverts 0)
  obtain ⟨ce⟩ := w.east.exists_first_outer_cut pr.2.2.1 m hep (hp₁ ▸ pverts (Fin.last p.length))
  obtain ⟨cs⟩ := w.south.exists_first_outer_cut pr.2.2.2 m hsp (hq₁ ▸ qverts (Fin.last q.length))
  exact ⟨⟨exitRadius m,hm,⟨m,rfl⟩,cw,cn,ce,cs,
    ⟨p,q,hp₀,hp₁,hq₀,hq₁,p.inside_of_vertices_inside pverts,q.inside_of_vertices_inside qverts⟩⟩⟩

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.actual_named_outer_cut_construction
