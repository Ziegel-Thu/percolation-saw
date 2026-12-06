import SoftConvexData
import SoftConvexScalar

namespace Q23.ConvexMoment

open MeasureTheory

/-- Finite-probability Hölder interpolation in exponential form, proved by
normalizing both factors and using weighted Young. This also covers θ = 0, 1. -/
private theorem finite_exp_interpolation {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F G H : Ω → ℝ) (a d θ c : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hF : d * (∫ x, Real.exp (F x) ∂μ) ≤ 1)
    (hG : a * (∫ x, Real.exp (G x) ∂μ) ≤ 1)
    (hH : ∀ x, H x ≤ θ * F x + (1-θ) * G x + c) :
    (d / a) ^ θ * a * (∫ x, Real.exp (H x) ∂μ) ≤ Real.exp c := by
  let q : ℝ := d / a
  have hq : 0 < q := div_pos hd ha
  have hqpow : 0 < q ^ θ := Real.rpow_pos_of_pos hq _
  have hinterp : ∀ x, q ^ θ * a * Real.exp (H x) ≤
      Real.exp c * (θ * (d * Real.exp (F x)) + (1-θ) * (a * Real.exp (G x))) := by
    intro x
    have hgeom := Real.geom_mean_le_arith_mean2_weighted hθ (show 0 ≤ 1-θ by linarith)
      (show 0 ≤ d * Real.exp (F x) by positivity)
      (show 0 ≤ a * Real.exp (G x) by positivity) (show θ + (1-θ) = 1 by ring)
    have hid : q ^ θ * a * Real.exp (θ * F x + (1-θ) * G x + c) =
        Real.exp c * ((d * Real.exp (F x)) ^ θ * (a * Real.exp (G x)) ^ (1-θ)) := by
      rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos (by positivity : 0 < d * Real.exp (F x)),
        Real.rpow_def_of_pos (by positivity : 0 < a * Real.exp (G x))]
      rw [Real.log_mul (ne_of_gt hd) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
        Real.log_mul (ne_of_gt ha) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      dsimp [q]
      rw [Real.log_div (ne_of_gt hd) (ne_of_gt ha)]
      conv_lhs => rw [show a = Real.exp (Real.log a) from (Real.exp_log ha).symm]
      simp only [Real.log_exp, ← Real.exp_add]
      congr 1; ring
    calc
      _ ≤ q ^ θ * a * Real.exp (θ * F x + (1-θ) * G x + c) := by
        gcongr
        exact hH x
      _ = _ := hid
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeom (Real.exp_pos c).le
  have hint := integral_mono (Integrable.of_finite (μ := μ) (f := fun x => q ^ θ * a * Real.exp (H x)))
    (Integrable.of_finite (μ := μ) (f := fun x => Real.exp c *
      (θ * (d * Real.exp (F x)) + (1-θ) * (a * Real.exp (G x))))) hinterp
  simp only [integral_const_mul, integral_add (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ))] at hint
  have hlin : θ * (d * ∫ x, Real.exp (F x) ∂μ) +
      (1-θ) * (a * ∫ x, Real.exp (G x) ∂μ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hF hθ
    have h2 := mul_le_mul_of_nonneg_left hG (show 0 ≤ 1-θ by linarith)
    linarith
  calc
    (d/a)^θ * a * (∫ x, Real.exp (H x) ∂μ) ≤
        Real.exp c * (θ * (d * ∫ x, Real.exp (F x) ∂μ) +
          (1-θ) * (a * ∫ x, Real.exp (G x) ∂μ)) := hint
    _ ≤ Real.exp c * 1 := mul_le_mul_of_nonneg_left hlin (Real.exp_pos c).le
    _ = Real.exp c := mul_one _

/-- Conditional integration step: lower-dimensional moment + Euclidean
geometry + Holder + the genuine scalar two-point inequality. -/
theorem option_branch_bound_of_geometry
    (hmix : OptionDistanceMix) (hprojection : OptionDistanceProjectionOnly) :
    OptionBranchBound := by
  classical
  intro ι _ _ ν _ A
  dsimp only
  let μ := Measure.pi (fun i => ν (some i))
  let a : ℝ := μ.real (optionProjection A)
  intro ha hmoment b
  change 0 < a at ha
  let d : ℝ := μ.real (optionSection A b)
  have hd0 : 0 ≤ d := measureReal_nonneg
  have hda : d ≤ a := by
    apply measureReal_mono (μ := μ) (s₂ := optionProjection A) _ (by dsimp [μ]; finiteness)
    cases b <;> simp [optionProjection]
  have hpne : (optionProjection A).Nonempty := by
    by_contra h
    have he : optionProjection A = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simp [a, he] at ha
  have hA : A.Nonempty := by
    obtain ⟨x, hx⟩ := hpne
    rcases hx with hx | hx
    · exact ⟨joinOption false x, hx⟩
    · exact ⟨joinOption true x, hx⟩
  let F : (ι → Bool) → ℝ := fun x => (convexDistance x (optionSection A b))^2 / 4
  let G : (ι → Bool) → ℝ := fun x => (convexDistance x (optionProjection A))^2 / 4
  let H : (ι → Bool) → ℝ := fun x => (convexDistance (joinOption b x) A)^2 / 4
  have hG : a * (∫ x, Real.exp (G x) ∂μ) ≤ 1 := by
    exact hmoment (fun i => ν (some i)) (optionProjection A)
  have hF : d * (∫ x, Real.exp (F x) ∂μ) ≤ 1 := by
    exact hmoment (fun i => ν (some i)) (optionSection A b)
  change (∫ x, Real.exp (H x) ∂μ) ≤ (2 - d / a) / a
  by_cases hd : d = 0
  · -- A null section need not be empty: use only projection geometry here.
    have hpoint : ∀ x, H x ≤ 0 * G x + (1 - 0) * G x + 1 / 4 := by
      intro x
      have h := hprojection ι A b x hA
      dsimp [H, G]
      nlinarith
    have hint := finite_exp_interpolation μ G G H a a 0 (1/4) ha ha (by norm_num)
      (by norm_num) hG hG hpoint
    have hint' : a * (∫ x, Real.exp (H x) ∂μ) ≤ Real.exp (1/4) := by
      simpa using hint
    have hexp : Real.exp (1/4 : ℝ) ≤ 2 := by
      have he := Real.exp_bound_div_one_sub_of_interval (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      norm_num at he ⊢
      linarith
    rw [hd]
    simp only [zero_div, sub_zero]
    apply (le_div_iff₀ ha).2
    simpa only [mul_comm] using hint'.trans hexp
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
    have hsne : (optionSection A b).Nonempty := by
      by_contra h
      have he : optionSection A b = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      simp [d, he] at hdpos
    let q : ℝ := d / a
    have hq : 0 < q := div_pos hdpos ha
    have hq1 : q ≤ 1 := (div_le_one ha).2 hda
    obtain ⟨θ, hθ0, hθ1, hscalar⟩ := convex_distance_two_point q hq.le hq1
    have hpoint : ∀ x, H x ≤ θ * F x + (1 - θ) * G x + (1-θ)^2 / 4 := by
      intro x
      have h := hmix ι A b x θ hsne hθ0 hθ1
      dsimp [H, F, G]
      nlinarith
    have hint := finite_exp_interpolation μ F G H a d θ ((1-θ)^2/4)
      ha hdpos hθ0 hθ1 hF hG hpoint
    have hqpow : 0 < q ^ θ := Real.rpow_pos_of_pos hq _
    have hineq : q ^ θ * (a * ∫ x, Real.exp (H x) ∂μ) ≤ q ^ θ * (2 - q) := by
      have h := hint.trans hscalar
      dsimp [q] at *
      nlinarith
    have hfinal : a * (∫ x, Real.exp (H x) ∂μ) ≤ 2 - q :=
      le_of_mul_le_mul_left hineq hqpow
    apply (le_div_iff₀ ha).2
    change (∫ x, Real.exp (H x) ∂μ) * a ≤ 2 - d / a
    dsimp [q] at hfinal
    linarith


end Q23.ConvexMoment
#print axioms Q23.ConvexMoment.option_branch_bound_of_geometry
