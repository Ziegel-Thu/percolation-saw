import SoftCore
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

open MeasureTheory Set
namespace Q23

/-- Distribution-free mean/median conversion from the one-dimensional Gaussian
 tail. This statement contains neither convexity nor the desired mean tail. -/
def FiniteMedianMeanGap : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (g : (ι → Bool) → ℝ) (L m : ℝ), 0 < L →
      (∀ r : ℝ, 0 < r →
        (Measure.pi ν).real {x | |g x - m| > r} ≤
          4 * Real.exp (-(r ^ 2) / (4 * L ^ 2))) →
      |(∫ x, g x ∂(Measure.pi ν)) - m| ≤ 4 * L

/-- Integrate a Gaussian upper tail after a threshold, with no sign condition on
`Y`.  This uses the layer-cake formula for its positive excess above `T`. -/
theorem integral_le_threshold_add_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Integrable Y μ)
    (A Q T : ℝ) (hA : 0 ≤ A) (hQ : 0 < Q) (hT : 0 < T)
    (htail : ∀ t : ℝ, 0 < t → μ.real {ω | t < Y ω} ≤ A * Real.exp (-t ^ 2 / Q)) :
    (∫ ω, Y ω ∂μ) ≤ T + (A * Real.exp (-T ^ 2 / Q)) * (Q / T) := by
  let Z : Ω → ℝ := fun ω => max (Y ω - T) 0
  let C : ℝ := A * Real.exp (-(T ^ 2 / Q))
  let b : ℝ := T / Q
  have hb : 0 < b := div_pos hT hQ
  have hC : 0 ≤ C := mul_nonneg hA (Real.exp_pos _).le
  have hZ : Integrable Z μ := by
    change Integrable ((fun ω => Y ω - T) ⊔ (fun _ => (0 : ℝ))) μ
    exact (hY.sub (integrable_const T)).sup (integrable_const 0)
  have hZnonneg : ∀ ω, 0 ≤ Z ω := fun ω => le_max_right _ _
  let tail : ℝ → ℝ := fun r => μ.real {ω | r < Z ω}
  have htail_meas : Measurable tail := by
    apply Antitone.measurable
    intro a b hab
    apply measureReal_mono
    · intro ω hω
      exact lt_of_le_of_lt hab hω
    · exact (measure_lt_top μ _).ne
  have htail_bound : ∀ r : ℝ, 0 < r → tail r ≤ C * Real.exp (-b * r) := by
    intro r hr
    have hset : {ω | r < Z ω} = {ω | T + r < Y ω} := by
      ext ω
      simp only [mem_setOf_eq, Z, lt_max_iff]
      constructor
      · rintro (h | h)
        · linarith
        · linarith
      · intro h
        left
        linarith
    have hquad : -(T + r) ^ 2 ≤ -(T ^ 2 + T * r) := by
      nlinarith [sq_nonneg r, mul_nonneg hT.le hr.le]
    have harg : -(T + r) ^ 2 / Q ≤ -(T ^ 2 / Q) + (-b * r) := by
      calc
        _ ≤ -(T ^ 2 + T * r) / Q := div_le_div_of_nonneg_right hquad hQ.le
        _ = _ := by dsimp [b]; ring
    calc
      tail r = μ.real {ω | T + r < Y ω} := by
        change μ.real {ω | r < Z ω} = _
        rw [hset]
      _ ≤ A * Real.exp (-(T + r) ^ 2 / Q) := htail (T + r) (by linarith)
      _ ≤ A * Real.exp (-(T ^ 2 / Q) + (-b * r)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hA
      _ = C * Real.exp (-b * r) := by rw [Real.exp_add]; dsimp [C]; ring
  have hneg : -b < 0 := neg_lt_zero.mpr hb
  have henv : Integrable (fun r : ℝ => C * Real.exp (-b * r))
      (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi hneg 0).const_mul C
  have hnonneg : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ tail r :=
    Filter.Eventually.of_forall fun _ => measureReal_nonneg
  have hbound : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      tail r ≤ C * Real.exp (-b * r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact htail_bound r hr
  have htail_int : Integrable tail (volume.restrict (Ioi (0 : ℝ))) :=
    henv.mono_nonneg htail_meas.aestronglyMeasurable hnonneg hbound
  have htail_integral : (∫ r in Ioi (0 : ℝ), tail r) ≤ C * (Q / T) := by
    calc
      _ ≤ ∫ r in Ioi (0 : ℝ), C * Real.exp (-b * r) :=
        integral_mono_ae htail_int henv hbound
      _ = C * (Q / T) := by
        rw [integral_const_mul, integral_exp_mul_Ioi hneg]
        simp only [mul_zero, Real.exp_zero]
        dsimp [b]
        field_simp
  have hY_upper : (∫ ω, Y ω ∂μ) ≤ T + ∫ ω, Z ω ∂μ := by
    have h := integral_mono hY ((integrable_const T).add hZ) (fun ω => by
      have hz := le_max_left (Y ω - T) 0
      dsimp [Z]
      linarith)
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const T) hZ, integral_const] at h
    simpa using h
  calc
    _ ≤ T + ∫ ω, Z ω ∂μ := hY_upper
    _ = T + ∫ r in Ioi (0 : ℝ), tail r := by
      rw [hZ.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hZnonneg)]
    _ ≤ _ := by simpa [C, neg_div] using add_le_add_left htail_integral T

theorem finite_median_mean_gap : FiniteMedianMeanGap := by
  intro ι _ _ ν _ g L m hL htail
  let μ : Measure (ι → Bool) := Measure.pi ν
  have hg : Integrable g μ := Integrable.of_finite
  have hY : Integrable (fun x => |g x - m|) μ :=
    (hg.sub (integrable_const m)).abs
  have hYtail : ∀ t : ℝ, 0 < t →
      μ.real {x | t < |g x - m|} ≤ 4 * Real.exp (-t ^ 2 / (4 * L ^ 2)) := by
    intro t ht
    exact htail t ht
  have hgap := integral_le_threshold_add_exp_tail μ (fun x => |g x - m|) hY
    4 (4 * L ^ 2) (3 * L) (by norm_num) (by positivity) (by positivity) hYtail
  have hexp_lower : (16 / 3 : ℝ) ≤ Real.exp (9 / 4) := by
    have h := Real.quadratic_le_exp_of_nonneg (x := (9 / 4 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hexp_upper : Real.exp (-(9 / 4 : ℝ)) ≤ 3 / 16 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hcoeff : 4 * Real.exp (-(3 * L) ^ 2 / (4 * L ^ 2)) *
      ((4 * L ^ 2) / (3 * L)) = (16 / 3 : ℝ) * L * Real.exp (-(9 / 4 : ℝ)) := by
    have harg : -(3 * L) ^ 2 / (4 * L ^ 2) = -(9 / 4 : ℝ) := by
      field_simp
      <;> ring
    rw [harg]
    field_simp
    <;> ring
  have htail_small : (16 / 3 : ℝ) * L * Real.exp (-(9 / 4 : ℝ)) ≤ L := by
    have h := mul_le_mul_of_nonneg_left hexp_upper (show 0 ≤ (16 / 3 : ℝ) * L by positivity)
    nlinarith
  have hYbound : (∫ x, |g x - m| ∂μ) ≤ 4 * L := by
    rw [hcoeff] at hgap
    linarith
  have hcenter : (∫ x, g x ∂μ) - m = ∫ x, (g x - m) ∂μ := by
    rw [integral_sub hg (integrable_const m)]
    simp
  rw [hcenter]
  exact abs_integral_le_integral_abs.trans hYbound

end Q23
#print axioms Q23.integral_le_threshold_add_exp_tail
#print axioms Q23.finite_median_mean_gap
