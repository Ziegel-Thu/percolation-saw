import RepairCombingCutAtomicDarts
import RepairCombingCutDualWindowReverse

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- An interior point on a named incidence can be chosen inside a
given local radius, with a true transverse window. -/
theorem atomicIncident_short_window
    {full : List Piece} {x : GeoPlane} (clean : CleanAtomicOverlay full)
    (P : AtomicIncident full x) (r : ℝ) (hr : 0 < r)
    (u : GeoPlane) (hu : IsDirection u) (hlev : ∀ E ∈ full, hgt u E.1 ≠ hgt u E.2) :
    ∃ (s : ℝ) (W : EdgeSideWindow full u), 0 < s ∧ s < r ∧
      W.a = P.val.1 ∧ W.b = P.val.2 ∧ W.p = x+s • dir (P.farEnd-x) ∧
      dist W.p x < r ∧ det (dir (P.farEnd-x)) u ≠ 0 := by
  classical
  let d := dir (P.farEnd-x)
  have hz : P.farEnd ≠ x := P.farEnd_ne clean
  have hd : IsDirection d := isDirection_dir (sub_ne_zero.2 hz)
  have hdist : 0 < dist x P.farEnd := dist_pos.2 hz.symm
  let s := min r (dist x P.farEnd) / 2
  have hlo : 0 < min r (dist x P.farEnd) := lt_min hr hdist
  have hs : 0 < s := half_pos hlo
  have hsr : s < r := (half_lt_self hlo).trans_le (min_le_left _ _)
  have hsL : s < dist x P.farEnd := (half_lt_self hlo).trans_le (min_le_right _ _)
  have hp := radial_point_in_openSegment hz hs hsL
  rw [P.openSegment_eq] at hp
  let z : openSegment ℝ P.val.1 P.val.2 := ⟨x+s • d,hp⟩
  let W := (atomicWindowAt clean u hu hlev P.val P.property.1 z).val
  have hW : W.a = P.val.1 ∧ W.b = P.val.2 ∧ W.p = x+s • d :=
    (atomicWindowAt clean u hu hlev P.val P.property.1 z).property
  have hwr : dist W.p x < r := by
    rw [hW.2.2,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs,hd,mul_one]
    exact hsr
  have h0 : hgt u P.farEnd ≠ hgt u x := by
    have hh := hlev P.val P.property.1
    unfold AtomicIncident.farEnd
    split
    · rename_i h
      exact fun he => hh ((congrArg (hgt u) h).trans he.symm)
    · rename_i h
      exact fun he => hh (he.trans (congrArg (hgt u) (P.property.2.resolve_left h)).symm)
  have hn : det d u ≠ 0 := by
    intro h
    have eq : ‖P.farEnd-x‖ • d = P.farEnd-x := smul_norm_dir (sub_ne_zero.2 hz)
    have hh := congrArg (fun z => det z u) eq
    rw [det_smul_left,h,mul_zero] at hh
    have h' : atomicSide x P.farEnd u = 0 := hh.symm
    rw [atomicSide_ray_relation,sub_eq_zero] at h'
    exact h0 h'.symm
  exact ⟨s,W,hs,hsr,hW.1,hW.2.1,hW.2.2,hwr,hn⟩

/-- A genuine atomic incidence has a short pair of opposite oriented
windows inside any given positive local radius. The faces in the record
are exactly the two original faces of that piece up to exchange. -/
theorem atomicIncident_radial_windows
    {full : List Piece} {x : GeoPlane} (clean : CleanAtomicOverlay full)
    (P : AtomicIncident full x) (r : ℝ) (hr : 0 < r)
    (u : GeoPlane) (hu : IsDirection u) (hlev : ∀ E ∈ full, hgt u E.1 ≠ hgt u E.2)
    (L R : OverlayFace full)
    (correct : ∀ (w : GeoPlane) (K : EdgeSideWindow full w),
     K.a = P.val.1 → K.b = P.val.2 →
       (OverlayFace.minus K = L ∧ OverlayFace.plus K = R) ∨
       (OverlayFace.minus K = R ∧ OverlayFace.plus K = L)) :
    ∃ D : DartSectorWindows full x (dir (P.farEnd-x)) r,
      (L = OverlayFace.plus D.cw ∧ R = OverlayFace.plus D.ccw) ∨
      (R = OverlayFace.plus D.cw ∧ L = OverlayFace.plus D.ccw) := by
  obtain ⟨s,W,hs,_,hA,hB,hP,hwr,hn⟩ := atomicIncident_short_window clean P r hr u hu hlev
  obtain ⟨D,hD⟩ := radialWindow_sectorRecord W hs hP hwr hn
  have hL := correct u W hA hB
  refine ⟨D,?_⟩
  rcases hD with a|a <;> rcases hL with b|b
  · exact Or.inl ⟨b.1.symm.trans a.1.symm,b.2.symm.trans a.2.symm⟩
  · exact Or.inr ⟨b.1.symm.trans a.1.symm,b.2.symm.trans a.2.symm⟩
  · exact Or.inr ⟨b.2.symm.trans a.1.symm,b.1.symm.trans a.2.symm⟩
  · exact Or.inl ⟨b.2.symm.trans a.1.symm,b.1.symm.trans a.2.symm⟩

end Q23.Repair
#print axioms Q23.Repair.atomicIncident_radial_windows
