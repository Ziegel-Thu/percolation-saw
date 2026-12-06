import RepairCombingCutDualFaces

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- A polygonal overlay already split into atomic simple pieces, with
only endpoints shared among distinct pieces. -/
structure CleanAtomicOverlay (full : List Piece) : Prop where
  nodup : full.Nodup
  nondeg : ∀ P ∈ full, P.Nondeg
  interiors_avoid : ∀ P ∈ full, ∀ Q ∈ full, P ≠ Q →
    Disjoint (openSegment ℝ P.1 P.2) Q.seg

private theorem mem_cover_atomic {p : GeoPlane} {full : List Piece} :
    p ∈ cover full ↔ ∃ P ∈ full, p ∈ P.seg := by simp [cover,Set.mem_iUnion]

def overlaySweep (x y : GeoPlane) (t : ℝ) : GeoPlane := x+t • (y-x)

theorem overlaySweep_continuous (x y : GeoPlane) : Continuous (overlaySweep x y) :=
  continuous_const.add (continuous_id.smul continuous_const)

@[simp] theorem overlaySweep_zero (x y : GeoPlane) : overlaySweep x y 0 = x := by simp [overlaySweep]
@[simp] theorem overlaySweep_one (x y : GeoPlane) : overlaySweep x y 1 = y := by simp [overlaySweep]

theorem atomicSide_eval_sweep (a b x y : GeoPlane) (t : ℝ) :
    atomicSide a b (overlaySweep x y t) =
      atomicSide a b x + t*atomicSide a b (y-x) := by
  rw [overlaySweep,map_add,map_smul,smul_eq_mul]

theorem atomicSide_ray_relation (a b u : GeoPlane) :
    atomicSide a b u = hgt u a - hgt u b := by
  change hgt (b-a) u = _
  simp only [hgt_eq,Plane.sub_apply]
  ring

private theorem clean_piece_interior {x : GeoPlane} {P : Piece}
    (h : x ∈ P.seg) (h1 : x ≠ P.1) (h2 : x ≠ P.2) :
    x ∈ openSegment ℝ P.1 P.2 := by
  obtain ⟨t, h0, hT, rfl, _⟩ := exists_param_of_mem_segment h
  have ht0 : 0 < t := lt_of_le_of_ne h0 (fun h => h1 (by rw [← h,AffineMap.lineMap_apply_zero]))
  have ht1 : t < 1 := lt_of_le_of_ne hT (fun h => h2 (by rw [h,AffineMap.lineMap_apply_one]))
  rw [openSegment_eq_image_lineMap]
  exact ⟨t,⟨ht0,ht1⟩,rfl⟩

private theorem affine_sweep_finite_bad (full : List Piece) (x y : GeoPlane)
    (transverse : ∀ P ∈ full, atomicSide P.1 P.2 (y-x) ≠ 0) :
    {t : ℝ | overlaySweep x y t ∈ cover full}.Finite := by
  classical
  have hf (P : Piece) (hP : P ∈ full) :
      {t : ℝ | overlaySweep x y t ∈ P.seg}.Finite := by
    apply Set.Subsingleton.finite
    intro r hr s hs
    have hr' := atomicSide_eq_of_mem P.1 P.2 (overlaySweep x y r) hr
    have hs' := atomicSide_eq_of_mem P.1 P.2 (overlaySweep x y s) hs
    rw [atomicSide_eval_sweep] at hr' hs'
    apply mul_right_cancel₀ (transverse P hP)
    linarith
  have hh := full.finite_toSet.biUnion hf
  exact hh.subset (by
    intro t ht
    obtain ⟨P,hP,hPt⟩ := mem_cover_atomic.mp ht
    exact mem_iUnion₂.mpr ⟨P,hP,hPt⟩)

/-- An affine leg avoiding every atomic endpoint and parallel direction
has genuine dual reachability. Both exclusions are finite-line
conditions, handled independently of the local planar topology. -/
theorem overlay_dual_reachable_of_clean_affine
    (full : List Piece) (clean : CleanAtomicOverlay full) {x y : GeoPlane}
    (hx : x ∉ cover full) (hy : y ∉ cover full)
    (transverse : ∀ P ∈ full, atomicSide P.1 P.2 (y-x) ≠ 0)
    (offEnds : ∀ P ∈ full, ∀ t ∈ Icc (0:ℝ) 1,
       overlaySweep x y t ≠ P.1 ∧ overlaySweep x y t ≠ P.2) :
    (OverlayFace.dual full).Reachable (OverlayFace.atPoint x hx) (OverlayFace.atPoint y hy) := by
  classical
  obtain ⟨dir,hd,hlev⟩ := exists_direction_hgt_ne full clean.nondeg
  have h0 : overlaySweep x y 0 ∉ cover full := by simpa using hx
  have h1 : overlaySweep x y 1 ∉ cover full := by simpa using hy
  have t := overlay_dual_reachable_of_transverse_sweep full (overlaySweep x y)
    (overlaySweep_continuous x y) (affine_sweep_finite_bad full x y transverse) (h0 := h0) (h1 := h1)
  have ht := t (by
    intro s hs hbad
    obtain ⟨P,hP,hm⟩ := mem_cover_atomic.mp hbad
    obtain ⟨hn1,hn2⟩ := offEnds P hP s hs
    have hsI := clean_piece_interior hm hn1 hn2
    obtain ⟨W,hWa,hWb,hWp⟩ := exists_edgeSideWindow full dir P.1 P.2 (overlaySweep x y s)
      hd hlev clean.nodup (by simpa using hP) hsI (by
        intro Q hQ hneq
        have hne : P ≠ Q := fun h => hneq (by rw [← h])
        exact Set.disjoint_left.mp (clean.interiors_avoid P hP Q hQ hne) hsI)
    obtain ⟨ε,hε,hB⟩ := W.exists_isolating_halfball
    let ψ := atomicSide P.1 P.2
    have hψ : ψ dir ≠ 0 := by
      change atomicSide P.1 P.2 dir ≠ _
      rw [atomicSide_ray_relation,sub_ne_zero]
      exact hlev P hP
    let φ := if 0 < ψ dir then ψ else -ψ
    have hφ : 0 < φ dir := by
      dsimp [φ]
      split
      · assumption
      · rw [LinearMap.neg_apply]
        rcases lt_or_gt_of_ne hψ with hh | hh <;> linarith
    refine ⟨dir,W,φ,ε,1,hWp,hd,hφ,hε,one_pos,?_,?_⟩
    · intro z hz hzc
      have ht := hB z hz hzc
      rw [hWa,hWb] at ht
      unfold φ
      split
      · exact ht
      · simp only [LinearMap.neg_apply]; exact congrArg Neg.neg ht
    · intro u _ hu he
      rw [hWp] at he
      have hv : ψ (overlaySweep x y u) = ψ (overlaySweep x y s) := by
        unfold φ at he
        split at he
        · exact he
        · simpa only [LinearMap.neg_apply,neg_inj] using he
      dsimp [ψ] at hv
      simp only [atomicSide_eval_sweep] at hv
      have eq : u * atomicSide P.1 P.2 (y-x) = s * atomicSide P.1 P.2 (y-x) := by linarith
      exact hu (mul_right_cancel₀ (transverse P hP) eq))
  simpa using ht

end Q23.Repair
#print axioms Q23.Repair.overlay_dual_reachable_of_clean_affine
