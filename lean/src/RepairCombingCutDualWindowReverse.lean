import RepairCombingCutSectorRotation

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

theorem det_neg_right_exact (u v : GeoPlane) : det u (-v) = -det u v := by
  rw [← neg_one_smul ℝ v,det_smul_right]
  ring

theorem hgt_neg_direction (u z : GeoPlane) : hgt (-u) z = -hgt u z := by
  change det (-u) z = -det u z
  rw [← neg_one_smul ℝ u,det_smul_left]
  ring

/-- Reversing the oriented ray at the same actual edge window exchanges
the two observed face components and changes nothing else. -/
def EdgeSideWindow.reverse {full : List Piece} {u : GeoPlane}
    (W : EdgeSideWindow full u) : EdgeSideWindow full (-u) where
  a := W.a
  b := W.b
  p := W.p
  piece_mem := W.piece_mem
  dir_unit := by change ‖-u‖ = 1; rw [norm_neg]; exact W.dir_unit
  nonlevel := by
    rw [hgt_neg_direction,hgt_neg_direction]
    exact fun h => W.nonlevel (neg_injective h)
  on_edge := W.on_edge
  unique := W.unique
  t₀ := W.t₀
  tpos := W.tpos
  avoid t ht₁ ht₂ ht := by
    rw [smul_neg,← neg_smul]
    exact W.avoid (-t) (by linarith) (by linarith) (neg_ne_zero.mpr ht)

theorem EdgeSideWindow.reverse_plus {full : List Piece} {u : GeoPlane}
    (W : EdgeSideWindow full u) : OverlayFace.plus W.reverse = OverlayFace.minus W := by
  apply Subtype.ext
  change connectedComponentIn (cover full)ᶜ (W.p+W.t₀ • (-u)) =
    connectedComponentIn (cover full)ᶜ (W.p-W.t₀ • u)
  rw [smul_neg,sub_eq_add_neg]

theorem EdgeSideWindow.reverse_minus {full : List Piece} {u : GeoPlane}
    (W : EdgeSideWindow full u) : OverlayFace.minus W.reverse = OverlayFace.plus W := by
  apply Subtype.ext
  change connectedComponentIn (cover full)ᶜ (W.p-W.t₀ • (-u)) =
    connectedComponentIn (cover full)ᶜ (W.p+W.t₀ • u)
  rw [smul_neg,sub_neg_eq_add]

/-- An actual window with known radial position and any transverse
direction supplies both oriented angular windows. Its two reported
faces are read from the same physical point. -/
theorem radialWindow_sectorRecord {full : List Piece} {u x d : GeoPlane} {r s : ℝ}
    (W : EdgeSideWindow full u) (hs : 0 < s) (hpos : W.p = x+s • d)
    (hnear : dist W.p x < r) (hn : det d u ≠ 0) :
    ∃ D : DartSectorWindows full x d r,
      (OverlayFace.plus D.cw = OverlayFace.minus W ∧
       OverlayFace.plus D.ccw = OverlayFace.plus W) ∨
      (OverlayFace.plus D.cw = OverlayFace.plus W ∧
       OverlayFace.plus D.ccw = OverlayFace.minus W) := by
  rcases lt_or_gt_of_ne hn with h|h
  · refine ⟨⟨u,-u,W,W.reverse,s,s,hs,hs,hpos,hpos,hnear,hnear,h,?_⟩,?_⟩
    · rw [det_neg_right_exact]; linarith
    · exact Or.inr ⟨rfl,W.reverse_plus⟩
  · refine ⟨⟨-u,u,W.reverse,W,s,s,hs,hs,hpos,hpos,hnear,hnear,?_,h⟩,?_⟩
    · rw [det_neg_right_exact]; linarith
    · exact Or.inl ⟨W.reverse_plus,rfl⟩

end Q23.Repair
#print axioms Q23.Repair.radialWindow_sectorRecord
