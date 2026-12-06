import RepairCombingCutAtomicDrawing

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

private theorem on_ray_det_zero {d y : GeoPlane} (hy : y ≠ 0) (hd : dir y = d) :
    det d y = 0 := by
  have h := smul_norm_dir hy
  rw [hd] at h
  calc det d y = det d (‖y‖ • d) := congrArg (det d) h.symm
    _ = 0 := by simp [det_self]

/-- In a one-ray neighborhood the two geometric sides of the leaf
incidence belong to the same full face. The two open half-balls can
meet through a point on the *opposite* radial direction. -/
theorem leaf_radial_window_faces_equal
    {full : List Piece} {x d u : GeoPlane} {r s : ℝ}
    (h : IsLocalRadius (cover full) x r)
    (hD : localDirs (cover full) x = {d}) (hd : IsDirection d)
    (W : EdgeSideWindow full u) (hp : W.p = x+s • d) (hs : 0 < s) (hsr : s < r)
    (hu : det d u ≠ 0) :
    OverlayFace.minus W = OverlayFace.plus W := by
  classical
  let root := x-s • d
  have hnorm (v : GeoPlane) (t : ℝ) (hv : IsDirection v) :
      dist (x+t • v) x = |t| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hv,mul_one]
  have hRoot : root ∈ ball x r := by
    change dist (x-s • d) x < r
    rw [sub_eq_add_neg,← neg_smul,hnorm d (-s) hd,abs_neg,abs_of_pos hs]
    exact hsr
  have hRootAway : root ∉ cover full := by
    intro hh
    have hsub : root-x = s • (-d) := by dsimp [root]; module
    have hnon : root-x ≠ 0 := by rw [hsub]; exact smul_ne_zero hs.ne' (neg_ne_zero.mpr hd.ne_zero)
    rcases (h.2 root hRoot.le).mp hh with h'|h'
    · exact hnon (sub_eq_zero.mpr h')
    · rw [hsub,dir_smul_of_isDirection (show IsDirection (-d) from by
        change ‖-d‖ = 1; rw [norm_neg]; exact hd) hs,hD] at h'
      have hh' : -d = d := h'
      exact hd.ne_zero (by
        have eq : (2:ℝ) • d = 0 := by
          rw [two_smul]
          exact (congrArg (d+·) hh'.symm).trans (add_neg_cancel _)
        exact (smul_eq_zero.mp eq).resolve_left (by norm_num))
  have allAway (y : GeoPlane) (hy : y ∈ ball x r) (hn : det d (y-x) ≠ 0) :
      y ∉ cover full := by
    intro hyc
    rcases (h.2 y hy.le).mp hyc with he|he
    · rw [he,sub_self] at hn
      exact hn (by simp [det])
    · rw [hD] at he
      have hne : y-x ≠ 0 := fun he' => hn (he' ▸ (by simp [det] : det d (0 : GeoPlane) = 0))
      exact hn (on_ray_det_zero hne he)
  have sameFace (y : GeoPlane) (hy : y ∈ ball x r) (hn : det d (y-x) ≠ 0) :
      y ∈ connectedComponentIn (cover full)ᶜ root := by
    have hS : segment ℝ y root ⊆ (cover full)ᶜ := by
      intro z hz
      obtain ⟨t,ht0,ht1,rfl,_⟩ := exists_param_of_mem_segment hz
      by_cases ht : t = 1
      · rw [ht,AffineMap.lineMap_apply_one]
        exact hRootAway
      · apply allAway
        · exact convex_ball x r |>.segment_subset hy hRoot hz
        · rw [AffineMap.lineMap_apply_module]
          have hsub : root-x = (-s) • d := by dsimp [root]; module
          have heq : (1-t) • y + t • root-x =
            (1-t) • (y-x)+t • (root-x) := by module
          rw [heq,hsub]
          simp only [det_add_right,det_smul_right,det_self,mul_zero,add_zero]
          exact mul_ne_zero (fun hh => ht (by linarith)) hn
    exact (convex_segment (𝕜 := ℝ) y root).isPreconnected.subset_connectedComponentIn
      (right_mem_segment ℝ _ _) hS (left_mem_segment ℝ _ _)
  let t := min W.t₀ (r-s)/2
  have ht : 0 < t := half_pos (lt_min W.tpos (sub_pos.mpr hsr))
  have htt : t ≤ W.t₀ := by
    have := min_le_left W.t₀ (r-s)
    dsimp [t] at ht ⊢
    linarith
  have htr : t < r-s := by
    have := min_le_right W.t₀ (r-s)
    dsimp [t] at ht ⊢
    linarith
  have Wdist : dist W.p x = s := by rw [hp,hnorm d s hd,abs_of_pos hs]
  have inside (z : ℝ) (hz : |z| ≤ t) : W.p+z • u ∈ ball x r := by
    have htri := dist_triangle (W.p+z • u) W.p x
    have hh : dist (W.p+z • u) W.p = |z| := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,W.dir_unit,mul_one]
    rw [hh,Wdist] at htri
    exact htri.trans_lt (by linarith)
  have sign (z : ℝ) (hz : z ≠ 0) : det d (W.p+z • u-x) ≠ 0 := by
    have h' : W.p+z • u-x = s • d+z • u := by rw [hp]; module
    rw [h',det_add_right,det_smul_right,det_smul_right,det_self,mul_zero,zero_add]
    exact mul_ne_zero hz hu
  have pP := W.nearby_plus ht htt
  have pM := W.nearby_minus ht htt
  have rootP := sameFace (W.p+t • u) (inside t (by rw [abs_of_pos ht])) (sign t ht.ne')
  have minusEq : W.p-t • u = W.p+(-t) • u := by module
  have rootM := sameFace (W.p-t • u)
    (by rw [minusEq]; exact inside (-t) (by rw [abs_neg,abs_of_pos ht]))
    (by rw [minusEq]; exact sign (-t) (neg_ne_zero.mpr ht.ne'))
  have outP : W.p+t • u ∉ cover full := connectedComponentIn_subset _ _ pP
  have outM : W.p-t • u ∉ cover full := connectedComponentIn_subset _ _ pM
  exact (OverlayFace.at_eq_minus W outM pM).symm.trans
    ((OverlayFace.at_eq_of_mem hRootAway outM rootM).symm.trans
      ((OverlayFace.at_eq_of_mem hRootAway outP rootP).trans (OverlayFace.at_eq_plus W outP pP)))

end Q23.Repair
#print axioms Q23.Repair.leaf_radial_window_faces_equal
