import RepairCombingCutDualBend
import Mathlib.Topology.LocallyConstant.Basic

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

private theorem window_ray_dist {u p : GeoPlane} (h : Schoenflies.Plane.IsDirection u)
    (t : ℝ) : dist (p + t • u) p = |t| := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,h,mul_one]

/-- Any window centered sufficiently near another point on the same
atomic piece has the same two components, with orientation determined
by the signed ray slope. -/
theorem align_edgeSideWindows {full : List Piece} {u v : GeoPlane}
    (W : EdgeSideWindow full u) (K : EdgeSideWindow full v)
    (φ : GeoPlane →ₗ[ℝ] ℝ) (hu : 0 < φ u) (hv : φ v ≠ 0)
    {ε : ℝ} (he : K.p ∈ ball W.p ε)
    (hp : φ K.p = φ W.p)
    (hB : ∀ x ∈ ball W.p ε, x ∈ cover full → φ x = φ W.p) :
    (0 < φ v → OverlayFace.minus K = OverlayFace.minus W ∧ OverlayFace.plus K = OverlayFace.plus W) ∧
    (φ v < 0 → OverlayFace.minus K = OverlayFace.plus W ∧ OverlayFace.plus K = OverlayFace.minus W) := by
  classical
  have hdist : dist K.p W.p < ε := he
  have hε : 0 < ε := lt_of_le_of_lt dist_nonneg hdist
  have hm : 0 < ε - dist K.p W.p := sub_pos.mpr hdist
  let t := min K.t₀ (ε - dist K.p W.p) / 2
  have ht : 0 < t := half_pos (lt_min K.tpos hm)
  have htK : t ≤ K.t₀ := by have := min_le_left K.t₀ (ε-dist K.p W.p); dsimp [t]; linarith [K.tpos]
  have htε : t < ε - dist K.p W.p := by
    have := min_le_right K.t₀ (ε-dist K.p W.p)
    dsimp [t]
    linarith
  have atBall (s : ℝ) (hs : |s| ≤ t) : K.p+s • v ∈ ball W.p ε := by
    have htri := dist_triangle (K.p+s • v) K.p W.p
    rw [window_ray_dist K.dir_unit] at htri
    change dist (K.p+s • v) W.p < ε
    linarith
  have hL : K.p-t • v ∈ ball W.p ε := by
    rw [sub_eq_add_neg,← neg_smul]
    exact atBall (-t) (by rw [abs_neg,abs_of_pos ht])
  have hR : K.p+t • v ∈ ball W.p ε := atBall t (by rw [abs_of_pos ht])
  have kL := K.nearby_minus ht htK
  have kR := K.nearby_plus ht htK
  have hLout : K.p-t • v ∉ cover full := connectedComponentIn_subset _ _ kL
  have hRout : K.p+t • v ∉ cover full := connectedComponentIn_subset _ _ kR
  have lk := OverlayFace.at_eq_minus K hLout kL
  have rk := OverlayFace.at_eq_plus K hRout kR
  obtain ⟨wL,wR⟩ := W.halfball_minus_plus W.dir_unit φ hu hε hB
  constructor
  · intro hpos
    have hls : φ (K.p-t • v) < φ W.p := by
      rw [map_sub,map_smul,smul_eq_mul,hp]
      exact sub_lt_self _ (mul_pos ht hpos)
    have hrs : φ W.p < φ (K.p+t • v) := by
      rw [map_add,map_smul,smul_eq_mul,hp]
      exact lt_add_of_pos_right _ (mul_pos ht hpos)
    exact ⟨lk.symm.trans (OverlayFace.at_eq_minus W hLout (wL _ hL hls)),
      rk.symm.trans (OverlayFace.at_eq_plus W hRout (wR _ hR hrs))⟩
  · intro hneg
    have hls : φ W.p < φ (K.p-t • v) := by
      rw [map_sub,map_smul,smul_eq_mul,hp]
      linarith [mul_neg_of_pos_of_neg ht hneg]
    have hrs : φ (K.p+t • v) < φ W.p := by
      rw [map_add,map_smul,smul_eq_mul,hp]
      linarith [mul_neg_of_pos_of_neg ht hneg]
    exact ⟨lk.symm.trans (OverlayFace.at_eq_plus W hLout (wR _ hL hls)),
      rk.symm.trans (OverlayFace.at_eq_minus W hRout (wL _ hR hrs))⟩

/-- Orient the supporting functional by the chosen ray. -/
noncomputable def windowSide (a b u : GeoPlane) : GeoPlane →ₗ[ℝ] ℝ :=
  if 0 < atomicSide a b u then atomicSide a b else -atomicSide a b

theorem windowSide_pos {a b u : GeoPlane} (h : hgt u a ≠ hgt u b) :
    0 < windowSide a b u u := by
  unfold windowSide
  split
  · assumption
  · rw [LinearMap.neg_apply]
    have hn : atomicSide a b u ≠ 0 := by rwa [atomicSide_ray_relation,sub_ne_zero]
    rcases lt_or_gt_of_ne hn with hh|hh <;> linarith

theorem windowSide_ne_zero {a b u v : GeoPlane} (h : hgt v a ≠ hgt v b) :
    windowSide a b u v ≠ 0 := by
  unfold windowSide
  split
  · rwa [atomicSide_ray_relation,sub_ne_zero]
  · rwa [LinearMap.neg_apply,neg_ne_zero,atomicSide_ray_relation,sub_ne_zero]

/-- On a single true edge the supporting half-ball constraint transfers
to either orientation of its normal. -/
theorem windowSide_level {a b u x y : GeoPlane} (h : atomicSide a b x = atomicSide a b y) :
    windowSide a b u x = windowSide a b u y := by
  unfold windowSide
  split
  · exact h
  · simp only [LinearMap.neg_apply,h]

end Q23.Repair
#print axioms Q23.Repair.align_edgeSideWindows
