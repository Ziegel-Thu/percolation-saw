import SoftCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Dependency-independent analytic auxiliaries for the finite-product convex
distance proof. Original theorem responsibility remains S09; keeping work here
prevents an unfinished scalar calculation from blocking model/mean modules. -/
namespace Q23

/-- The scalar logarithmic inequality underlying the two-point tensorisation. -/
theorem convex_distance_log_step (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    0 ≤ Real.log (1 + s) + (1 - 2 * s) * Real.log (1 - s) - s ^ 2 := by
  let G : ℝ → ℝ := fun x => Real.log (1 + x) + (1 - 2 * x) * Real.log (1 - x) - x ^ 2
  let G' : ℝ → ℝ := fun x => 2 * x ^ 2 / (1 - x ^ 2) - 2 * Real.log (1 - x) - 2 * x
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt G (G' x) x := by
    intro x hx
    have hp : 1 + x ≠ 0 := by have := hx.1; linarith
    have hm : 1 - x ≠ 0 := by have := hx.2; linarith
    have hd1 := ((hasDerivAt_id x).const_add 1).log hp
    have hd2 := ((hasDerivAt_id x).const_sub 1).log hm
    have hd3 := (((hasDerivAt_id x).const_mul 2).const_sub 1).mul hd2
    have hd := (hd1.add hd3).sub ((hasDerivAt_id x).pow 2)
    dsimp [G, G']
    have hden : 1 - x ^ 2 ≠ 0 := by have hx0 := hx.1; have hx1 := hx.2; nlinarith
    convert! hd using 1 <;> simp only [id_eq, Nat.cast_ofNat, pow_one, one_mul, mul_one]
    <;> field_simp [hp, hm, hden] <;> ring
  have hcont : ContinuousOn G (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), 0 ≤ G' x := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hx
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 - x by have := hx'.2; linarith)
    have hx0 : 0 ≤ x := hx'.1
    have hx1 : x ≤ 1 / 2 := hx'.2
    have hden : 0 < 1 - x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hfrac : 0 ≤ 2 * x ^ 2 / (1 - x ^ 2) := div_nonneg (by positivity) hden.le
    dsimp [G']
    linarith
  have hmono : MonotoneOn G (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
    · intro x hx
      exact (hderiv x (interior_subset hx)).hasDerivWithinAt
    · exact hnonneg
  have := hmono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num) ⟨hs0, hs1⟩ hs0
  simpa [G] using this

/-- The scalar inequality for an Option-coordinate section, including zero mass. -/
theorem convex_distance_two_point (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      Real.exp ((1 - θ) ^ 2 / 4) ≤ (2 - q) * q ^ θ := by
  by_cases hsmall : q ≤ 1 / 2
  · refine ⟨0, by norm_num, by norm_num, ?_⟩
    have he := Real.exp_bound_div_one_sub_of_interval (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    norm_num at he ⊢
    linarith
  · have hqpos : 0 < q := by linarith
    have hs0 : 0 ≤ 1 - q := by linarith
    have hs1 : 1 - q ≤ 1 / 2 := by linarith
    have hlog := convex_distance_log_step (1 - q) hs0 hs1
    have hlog' : 0 ≤ Real.log (2 - q) + (2 * q - 1) * Real.log q - (1 - q) ^ 2 := by
      convert hlog using 1 <;> congr 2 <;> ring
    have harg : (1 - (2 * q - 1)) ^ 2 / 4 ≤
        Real.log (2 - q) + (2 * q - 1) * Real.log q := by
      nlinarith
    refine ⟨2 * q - 1, by linarith, by linarith, ?_⟩
    calc
      Real.exp ((1 - (2 * q - 1)) ^ 2 / 4) ≤
          Real.exp (Real.log (2 - q) + (2 * q - 1) * Real.log q) := Real.exp_le_exp.mpr harg
      _ = (2 - q) * q ^ (2 * q - 1) := by
        rw [Real.exp_add, Real.exp_log (by linarith : 0 < 2 - q), Real.rpow_def_of_pos hqpos]
        congr 1
        congr 1
        ring

/-- Algebraic squared-distance estimate used in the convex-hull split. -/
theorem convex_distance_weighted_square (a b θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (θ * a + (1 - θ) * b) ^ 2 ≤ θ * a ^ 2 + (1 - θ) * b ^ 2 := by
  have h := mul_nonneg (mul_nonneg hθ (show 0 ≤ 1 - θ by linarith)) (sq_nonneg (a - b))
  nlinarith

/-- Finite-space exponential Markov conversion; no convexity or product law is
assumed.  It remains valid when the set has probability zero. -/
theorem finite_exp_moment_tail {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (A : Set Ω) (d : Ω → ℝ)
    (hd : ∀ x, 0 ≤ d x)
    (hm : μ.real A * (∫ x, Real.exp ((d x) ^ 2 / 4) ∂μ) ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) :
    μ.real A * μ.real {x | r ≤ d x} ≤ Real.exp (-(r ^ 2) / 4) := by
  classical
  let F : Ω → ℝ := fun x => Real.exp ((d x) ^ 2 / 4)
  let z : ℝ := r ^ 2 / 4
  have hF : MeasureTheory.Integrable F μ := MeasureTheory.Integrable.of_finite
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := F) (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)) hF (Real.exp z)
  have hsub : {x | r ≤ d x} ⊆ {x | Real.exp z ≤ F x} := by
    intro x hx
    apply Real.exp_le_exp.mpr
    dsimp [z, F]
    change r ≤ d x at hx
    have hd' := hd x
    nlinarith
  have hmu := MeasureTheory.measureReal_mono (μ := μ) hsub
  have hA : 0 ≤ μ.real A := MeasureTheory.measureReal_nonneg
  have hmul : μ.real A * (Real.exp z * μ.real {x | r ≤ d x}) ≤ 1 := by
    have hm1 := mul_le_mul_of_nonneg_left hmu (Real.exp_pos z).le
    have hm2 := mul_le_mul_of_nonneg_left (hm1.trans hmark) hA
    exact hm2.trans hm
  have hcancel : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    μ.real A * μ.real {x | r ≤ d x} =
        Real.exp (-z) * (μ.real A * (Real.exp z * μ.real {x | r ≤ d x})) := by
          calc
            _ = (Real.exp (-z) * Real.exp z) *
                (μ.real A * μ.real {x | r ≤ d x}) := by rw [hcancel, one_mul]
            _ = _ := by ring
    _ ≤ Real.exp (-z) * 1 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = Real.exp (-(r ^ 2) / 4) := by congr 1; dsimp [z]; ring

end Q23
#print axioms Q23.finite_exp_moment_tail
#print axioms Q23.convex_distance_log_step
#print axioms Q23.convex_distance_two_point
#print axioms Q23.convex_distance_weighted_square
