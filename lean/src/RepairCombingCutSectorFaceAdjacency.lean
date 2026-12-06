import RepairCombingCutDualAtomicIndex
import RepairCombingCutSectorPerturbation

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- Every actual consecutive-ray cone belongs to one genuine face of
the full drawing, with no need to assume the cone exhausts that face. -/
theorem sector_has_common_overlay_face {full : List Piece} {x d w : GeoPlane} {r : ℝ}
    (h : IsLocalRadius (cover full) x r)
    (hp : IsSectorPair (localDirs (cover full) x) d w) :
    ∃ F : OverlayFace full, cone x (arcCCW d w) r ⊆ F.val := by
  have hc := h.isConnected_cone hp
  obtain ⟨y,hy⟩ := hc.nonempty
  have hs : cone x (arcCCW d w) r ⊆ (cover full)ᶜ :=
    (h.cone_subset_ball_diff hp).trans (sdiff_subset_compl _ _)
  exact ⟨OverlayFace.atPoint y (hs hy), hc.isPreconnected.subset_connectedComponentIn hy hs⟩

private theorem cone_hit_of_transverse_ray
    {full : List Piece} {x ray a b c : GeoPlane} {r : ℝ} {s : ℝ}
    (W : EdgeSideWindow full ray) (wPos : W.p = x+s • c)
    (near : dist W.p x < r)
    (hes : ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → s • c+t • ray ∈ arcCCW a b) :
    ∃ y : GeoPlane, y ∈ W.plusFace ∧ y ∈ cone x (arcCCW a b) r := by
  obtain ⟨ε,hε,he⟩ := hes
  have hgap : 0 < r-dist W.p x := sub_pos.mpr near
  let t := min (min ε W.t₀) (r-dist W.p x)/2
  have ht : 0 < t := half_pos (lt_min (lt_min hε W.tpos) hgap)
  have hte : t < ε := by
    have hle := (min_le_left (min ε W.t₀) (r-dist W.p x)).trans (min_le_left ε W.t₀)
    dsimp [t]
    linarith
  have htt : t ≤ W.t₀ := by
    have hle := (min_le_left (min ε W.t₀) (r-dist W.p x)).trans (min_le_right ε W.t₀)
    dsimp [t]
    linarith [W.tpos]
  have htr : t < r-dist W.p x := by have := min_le_right (min ε W.t₀) (r-dist W.p x); dsimp [t]; linarith
  refine ⟨W.p+t • ray,W.nearby_plus ht htt,Plane.mem_cone_iff.mpr ⟨?_,?_⟩⟩
  · have eq : W.p+t • ray-x = s • c+t • ray := by rw [wPos]; module
    rw [eq]
    exact he t ht hte
  · have htri := dist_triangle (W.p+t • ray) W.p x
    have heq : dist (W.p+t • ray) W.p = t := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,W.dir_unit,mul_one,abs_of_pos ht]
    rw [heq] at htri
    linarith

/-- The two facing sides of consecutive original radial incidences
are the same actual face. The component comparison permits arbitrary
counterclockwise/clockwise transverse directions, not only perpendiculars. -/
theorem consecutive_radial_windows_share_face
    {full : List Piece} {x a b dirL dirR : GeoPlane} {r s t : ℝ}
    (h : IsLocalRadius (cover full) x r)
    (hp : IsSectorPair (localDirs (cover full) x) a b)
    (W : EdgeSideWindow full dirL) (K : EdgeSideWindow full dirR)
    (hs : 0 < s) (ht : 0 < t)
    (hw : W.p = x+s • a) (hk : K.p = x+t • b)
    (hwr : dist W.p x < r) (hkr : dist K.p x < r)
    (hW : 0 < det a dirL) (hK : det b dirR < 0) :
    OverlayFace.plus W = OverlayFace.plus K := by
  have ha := isDirection_of_mem_localDirs hp.1
  have hb := isDirection_of_mem_localDirs hp.2.1
  obtain ⟨p,hpW,hpC⟩ := cone_hit_of_transverse_ray W hw hwr
    (near_sector_left ha hb hp.2.2.1 hs hW)
  obtain ⟨q,hqK,hqC⟩ := cone_hit_of_transverse_ray K hk hkr
    (near_sector_right ha hb hp.2.2.1 ht hK)
  have compl : cone x (arcCCW a b) r ⊆ (cover full)ᶜ :=
    (h.cone_subset_ball_diff hp).trans (sdiff_subset_compl _ _)
  have hconn := (h.isConnected_cone hp).isPreconnected.subset_connectedComponentIn hpC compl hqC
  exact (OverlayFace.at_eq_plus W (compl hpC) hpW).symm.trans
    ((OverlayFace.at_eq_of_mem (compl hpC) (compl hqC) hconn).trans
      (OverlayFace.at_eq_plus K (compl hqC) hqK))

end Q23.Repair
#print axioms Q23.Repair.consecutive_radial_windows_share_face
