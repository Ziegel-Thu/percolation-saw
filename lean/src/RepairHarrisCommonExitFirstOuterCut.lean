import RepairHarrisCommonExitProper
import RepairHarrisCommonExitConnectors

open Set
namespace Q23.RepairPercolation.Harris

private def energy (x : ExitPlane) : ℝ := x.1^2+x.2^2

private def mix (x y : ExitPlane) (t : ℝ) : ExitPlane := (1-t) • x + t • y

private theorem energy_mix_le (x y : ExitPlane) {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    energy (mix x y t) ≤ (1-t)*energy x+t*energy y := by
  have eq : (1-t)*energy x+t*energy y - energy (mix x y t) =
      (1-t)*t*((x.1-y.1)^2 + (x.2-y.2)^2) := by
    simp [energy,mix,smul_eq_mul]
    ring
  have hp : 0 ≤ (1-t)*t*((x.1-y.1)^2 + (x.2-y.2)^2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h.2) h.1)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

theorem outer_segment_inside {R : ℝ} {x y : ExitPlane}
    (hx : x ∈ outerStrictDisc R) (hy : y ∈ outerStrictDisc R) :
    segment ℝ x y ⊆ outerStrictDisc R := by
  change energy x < R^2 at hx
  change energy y < R^2 at hy
  rw [segment_eq_image]
  rintro p ⟨t,ht,rfl⟩
  change energy (mix x y t) < R^2
  have e := energy_mix_le x y ht
  obtain h | h := eq_or_lt_of_le ht.1
  · subst t
    simpa [mix] using hx
  · linarith [mul_lt_mul_of_pos_left hy h,
      mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht.2)]

theorem outer_segment_inside_except_hit {R : ℝ} {x y : ExitPlane}
    (hx : x ∈ outerStrictDisc R) (hy : y.1^2+y.2^2 = R^2) :
    segment ℝ x y \ {y} ⊆ outerStrictDisc R := by
  change energy x < R^2 at hx
  change energy y = R^2 at hy
  rw [segment_eq_image]
  rintro p ⟨⟨t,ht,rfl⟩,hp⟩
  have h : t < 1 := lt_of_le_of_ne ht.2 (by
    intro e
    subst t
    apply hp
    simp)
  change energy (mix x y t) < R^2
  have e := energy_mix_le x y ht
  linarith [mul_lt_mul_of_pos_left hx (sub_pos.mpr h),
    congrArg (fun q : ℝ => t*q) hy]

theorem line_hits_outer_circle {R : ℝ} {x y : ExitPlane}
    (hx : x ∈ outerStrictDisc R) (hy : R^2 < y.1^2+y.2^2) :
    ∃ p ∈ openSegment ℝ x y, p.1^2+p.2^2 = R^2 := by
  change energy x < R^2 at hx
  change R^2 < energy y at hy
  let f : ℝ → ℝ := fun t => energy (mix x y t)
  have hf : Continuous f := by unfold f energy mix; fun_prop
  have hf₀ : f 0 = energy x := by simp [f,mix]
  have hf₁ : f 1 = energy y := by simp [f,mix]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    (show R^2 ∈ Icc (f 0) (f 1) from ⟨by rw [hf₀]; exact hx.le,by rw [hf₁]; exact hy.le⟩)
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (by
    intro eq
    rw [← eq,hf₀] at he
    exact (ne_of_lt hx) he)
  have ht₁ : t < 1 := lt_of_le_of_ne ht.2 (by
    intro eq
    rw [eq,hf₁] at he
    exact (ne_of_gt hy) he)
  refine ⟨mix x y t, ?_, he⟩
  rw [openSegment_eq_image]
  exact ⟨t,⟨ht₀,ht₁⟩,rfl⟩

/-- The first vertex outside gives the only clipped last segment; no
assumption that a ray is radially monotone is needed. -/
theorem ActualExitData.exists_first_outer_cut
    {n : ℕ} {d : Bool} {ω : Environment} {s : Fin 4} (w : ActualExitData n d ω s)
    (pr : w.proper) (m : ℕ)
    (hpoint : w.point ∈ outerStrictDisc (exitRadius m))
    (htip : exitPoint d w.tip ∈ outerStrictDisc (exitRadius m)) :
    Nonempty (FirstOuterCut w (exitRadius m)) := by
  have big : ∃ k : ℕ, (exitRadius m)^2 < energy (exitPoint d (w.ray k)) := by
    obtain ⟨k,hk⟩ := pr (exitRadius m) (by unfold exitRadius; positivity)
    exact ⟨k,hk k le_rfl (left_mem_segment ℝ _ _)⟩
  classical
  let K := Nat.find big
  have hK : (exitRadius m)^2 < energy (exitPoint d (w.ray K)) := Nat.find_spec big
  have inside : ∀ k < K, exitPoint d (w.ray k) ∈ outerStrictDisc (exitRadius m) := by
    intro k hk
    have no : ¬ (exitRadius m)^2 < energy (exitPoint d (w.ray k)) := Nat.find_min big hk
    have neq : energy (exitPoint d (w.ray k)) ≠ (exitRadius m)^2 :=
      physical_vertices_off_commonBoundary m d (w.ray k)
    exact lt_of_le_of_ne (le_of_not_gt no) neq
  have Kpos : 0 < K := by
    by_contra! h
    have eq : K = 0 := by omega
    rw [eq,w.atTip] at hK
    exact (not_lt_of_ge htip.le) hK
  let i := K - 1
  have hi : i < K := by dsimp [i]; omega
  have e : i+1 = K := by dsimp [i]; omega
  obtain ⟨p,hp,he⟩ := line_hits_outer_circle (inside i hi)
    (show (exitRadius m)^2 < energy (exitPoint d (w.ray (i+1))) by rw [e]; exact hK)
  exact ⟨⟨i,p,he,hp,outer_segment_inside hpoint htip,
    fun k hk => outer_segment_inside (inside k (by omega)) (inside (k+1) (by omega)),
    outer_segment_inside_except_hit (inside i hi) he⟩⟩

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.ActualExitData.exists_first_outer_cut
