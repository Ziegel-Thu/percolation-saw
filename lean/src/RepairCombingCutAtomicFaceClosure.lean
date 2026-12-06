import RepairCombingCutAtomicEdgeTransition

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

private theorem plus_ray_dist {p v : GeoPlane} (hv : IsDirection v) (t : ℝ) :
    dist (p+t • v) p = |t| := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hv,mul_one]

/-- Each center of a real transverse edge window is in the closure of
both incident faces, even when the two components are the same. -/
theorem EdgeSideWindow.center_mem_face_closures {L : List Piece} {u : GeoPlane}
    (W : EdgeSideWindow L u) : W.p ∈ closure (OverlayFace.minus W).val ∧
      W.p ∈ closure (OverlayFace.plus W).val := by
  constructor <;> apply Metric.mem_closure_iff.mpr <;> intro ε hε
  · let t := min ε W.t₀ / 2
    have ht : 0 < t := half_pos (lt_min hε W.tpos)
    have h₁ : t ≤ W.t₀ := (half_lt_self (lt_min hε W.tpos)).le.trans (min_le_right _ _)
    have h₂ : t < ε := (half_lt_self (lt_min hε W.tpos)).trans_le (min_le_left _ _)
    refine ⟨W.p-t • u,W.nearby_minus ht h₁,?_⟩
    rw [_root_.dist_comm,sub_eq_add_neg,← neg_smul,plus_ray_dist W.dir_unit,abs_neg,abs_of_pos ht]
    exact h₂
  · let t := min ε W.t₀ / 2
    have ht : 0 < t := half_pos (lt_min hε W.tpos)
    have h₁ : t ≤ W.t₀ := (half_lt_self (lt_min hε W.tpos)).le.trans (min_le_right _ _)
    have h₂ : t < ε := (half_lt_self (lt_min hε W.tpos)).trans_le (min_le_left _ _)
    refine ⟨W.p+t • u,W.nearby_plus ht h₁,?_⟩
    rw [_root_.dist_comm,plus_ray_dist W.dir_unit,abs_of_pos ht]
    exact h₂

/-- The whole actual named atom, including both original endpoints,
lies in the closed regions of its two incident faces. -/
theorem labelled_atom_in_closures
    {full : List Piece} (clean : CleanAtomicOverlay full) (P : Piece) (hP : P ∈ full)
    (L R : OverlayFace full)
    (hPface : ∀ (d : GeoPlane) (W : EdgeSideWindow full d),
      W.a = P.1 → W.b = P.2 →
        (OverlayFace.minus W = L ∧ OverlayFace.plus W = R) ∨
        (OverlayFace.minus W = R ∧ OverlayFace.plus W = L)) :
    P.seg ⊆ closure L.val ∩ closure R.val := by
  obtain ⟨u,hu,hlev⟩ := exists_direction_hgt_ne full clean.nondeg
  have hseg : openSegment ℝ P.1 P.2 ⊆ closure L.val ∩ closure R.val := by
    intro p hp
    let W := atomicWindowAt clean u hu hlev P hP ⟨p,hp⟩
    have hm := W.val.center_mem_face_closures
    change p ∈ closure L.val ∧ p ∈ closure R.val
    rcases hPface u W.val W.property.1 W.property.2.1 with h|h
    · simpa only [W.property.2.2,h.1,h.2] using hm
    · have he : W.val.p ∈ closure (OverlayFace.plus W.val).val ∧
          W.val.p ∈ closure (OverlayFace.minus W.val).val := hm.symm
      simpa only [W.property.2.2,h.1,h.2] using he
  apply (segment_subset_closure_openSegment (𝕜 := ℝ)).trans
  exact closure_minimal hseg (isClosed_closure.inter isClosed_closure)

end Q23.Repair
#print axioms Q23.Repair.labelled_atom_in_closures
