import SoftCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

open Filter MeasureTheory
open scoped Topology
namespace Q23

private lemma cooling_log_pos (n : ℕ) : 0 < logScale n := by
  unfold logScale
  apply Real.log_pos
  have := Real.exp_one_gt_two
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma cooling_beta_pos (n : ℕ) : 0 < coolingBeta n := by
  exact pow_pos (cooling_log_pos n) 7

/-- The actual cooling schedule diverges, so it eventually dominates any fixed β. -/
private lemma cooling_beta_atTop : Tendsto coolingBeta atTop atTop := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + Real.exp 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_pow_atTop (n := 7) (by norm_num)).comp (Real.tendsto_log_atTop.comp hx)

/-- The uniform finite-scale error vanishes along the actual cooling schedule. -/
private lemma cooling_error_tendsto :
    Tendsto (fun n : ℕ => coolingBeta n * Real.sqrt (Real.log ((n : ℝ) + 2) / n))
      atTop (nhds 0) := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + Real.exp 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => (logScale n)^15 / (n : ℝ)) atTop (nhds 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-(Real.exp 1)) 15 one_ne_zero).comp hx
    simpa only [Function.comp_def, one_mul, add_neg_cancel_right, logScale] using ht
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((logScale n)^15 / (n : ℝ))) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hlog
  apply squeeze_zero (fun n => mul_nonneg (cooling_beta_pos n).le (Real.sqrt_nonneg _)) _ hsqrt
  intro n
  have hlogle : Real.log ((n : ℝ) + 2) ≤ logScale n := by
    unfold logScale
    apply Real.log_le_log
    · positivity
    · have := Real.exp_one_gt_two
      linarith
  calc
    coolingBeta n * Real.sqrt (Real.log ((n : ℝ) + 2) / n) ≤
        coolingBeta n * Real.sqrt (logScale n / n) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlogle (Nat.cast_nonneg n)))
        (cooling_beta_pos n).le
    _ = Real.sqrt ((coolingBeta n)^2 * (logScale n / n)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (cooling_beta_pos n).le]
    _ = Real.sqrt ((logScale n)^15 / n) := by
      congr 1
      simp only [coolingBeta]
      ring

/-- (5.20). The finite-scale lower estimate is uniform in β; use it at βₙ,
then use monotonicity against every fixed positive integer temperature. -/
theorem soft_cooling_mean_of_uniform_bound
    (hestimates : SoftMeanEstimates) (hmean : SoftMeanLimitData)
    (p : ℝ) (hnonneg : ∀ β : ℝ, 0 < β → 0 ≤ softFreeEnergy p β) :
    Tendsto (fun n : ℕ => meanSoftLog p n (coolingBeta n) / (n : ℝ))
      atTop (nhds (zeroTemperatureFreeEnergy p)) := by
  obtain ⟨C, hC, hbound⟩ := hmean.2
  have hbdd : BddBelow (softFreeEnergy p '' Set.Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨β, hβ, rfl⟩
    exact hnonneg β hβ
  have hne : (softFreeEnergy p '' Set.Ioi 0).Nonempty := by
    exact ⟨softFreeEnergy p 1, ⟨1, by norm_num, rfl⟩⟩
  have hinf (β : ℝ) (hβ : 0 < β) : zeroTemperatureFreeEnergy p ≤ softFreeEnergy p β := by
    exact csInf_le hbdd ⟨β, hβ, rfl⟩
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have herr : Tendsto (fun n : ℕ => C * (coolingBeta n * Real.sqrt (Real.log ((n : ℝ) + 2) / n))) atTop (nhds 0) := by
      simpa using cooling_error_tendsto.const_mul C
    have hevent := herr.eventually_lt_const (sub_pos.mpr ha)
    filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with n hn hnonzero
    have hboundn := hbound p (coolingBeta n) (cooling_beta_pos n) n hnonzero
    have hinfn := hinf (coolingBeta n) (cooling_beta_pos n)
    nlinarith
  · intro a ha
    obtain ⟨y, ⟨β, hβ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne ha
    have hevent := (hmean.1 p β hβ).eventually_lt_const hlt
    have hbeta := cooling_beta_atTop.eventually_ge_atTop β
    filter_upwards [hevent, hbeta] with n hn hβn
    have hmono := hestimates.2 p β (coolingBeta n) hβ hβn n
    have hle := div_le_div_of_nonneg_right hmono (Nat.cast_nonneg n)
    exact lt_of_le_of_lt hle hn

/-- A summable concentration tail gives full-sequence centered convergence at
all roots, for any positive temperature schedule. This applies both to constant
and varying schedules and does not require independence across lengths. -/
theorem soft_fluctuations_of_summable_tails
    (hconcentration : SoftConcentrationBound) (β : ℕ → ℝ)
    (hβ : ∀ n, 0 < β n)
    (htail : ∀ ε : ℝ, 0 < ε →
      Summable (fun n : ℕ => 8 * Real.exp (-(ε ^ 2) * (n : ℝ) / (32 * (β n) ^ 2))))
    (p : ℝ) :
    ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex,
      Tendsto (fun n : ℕ =>
        (softLog ω v n (β n) - meanSoftLog p n (β n)) / (n : ℝ))
        atTop (nhds 0) := by
  have hbc (v : Vertex) (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂percolationMeasure p, ∀ᶠ n : ℕ in atTop,
        |(softLog ω v n (β n) - meanSoftLog p n (β n)) / (n : ℝ)| ≤ ε := by
    let S : ℕ → Set Environment := fun n =>
      {ω | ε < |(softLog ω v n (β n) - meanSoftLog p n (β n)) / (n : ℝ)|}
    have hmeasure : ∀ n : ℕ, (percolationMeasure p) (S n) ≤
        ENNReal.ofReal (8 * Real.exp (-(ε ^ 2) * (n : ℝ) / (32 * (β n) ^ 2))) := by
      intro n
      by_cases hn : n = 0
      · subst n
        simp [S, hε.not_gt]
      · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
        have ht : 0 < ε * (n : ℝ) := mul_pos hε hnpos
        have hS : S n = {ω | |softLog ω v n (β n) - meanSoftLog p n (β n)| > ε * (n : ℝ)} := by
          ext ω
          simp only [S, Set.mem_setOf_eq, abs_div, abs_of_nonneg hnpos.le]
          exact (lt_div_iff₀ hnpos)
        rw [hS, ← ofReal_measureReal (measure_ne_top _ _)]
        apply ENNReal.ofReal_le_ofReal
        have h := hconcentration p (β n) (hβ n) v n (Nat.one_le_iff_ne_zero.mpr hn) (ε * (n : ℝ)) ht
        convert h using 1 <;> congr 2
        field_simp
    have hsum : (∑' n, (percolationMeasure p) (S n)) ≠ ⊤ :=
      ne_top_of_le_ne_top (htail ε hε).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hmeasure)
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    filter_upwards [hω] with n hn
    exact le_of_not_gt hn
  have hcount : ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex, ∀ k : ℕ,
      ∀ᶠ n : ℕ in atTop,
        |(softLog ω v n (β n) - meanSoftLog p n (β n)) / (n : ℝ)| ≤ 1 / ((k : ℝ) + 1) := by
    apply ae_all_iff.mpr
    intro v
    apply ae_all_iff.mpr
    intro k
    exact hbc v _ (by positivity)
  filter_upwards [hcount] with ω hω
  intro v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω v k] with n hn
  simpa only [Real.dist_eq, sub_zero] using lt_of_le_of_lt hn hk

/-- The actual cooling concentration bound is summable, by comparison with
`8 / n²` once the logarithmic scale is sufficiently small relative to `n`. -/
private lemma cooling_concentration_tail_summable (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => 8 * Real.exp (-(ε ^ 2) * (n : ℝ) / (32 * (coolingBeta n) ^ 2))) := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + Real.exp 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => (logScale n)^15 / (n : ℝ)) atTop (nhds 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-(Real.exp 1)) 15 one_ne_zero).comp hx
    simpa only [Function.comp_def, one_mul, add_neg_cancel_right, logScale] using ht
  have hevent := hlog.eventually_lt_const (show 0 < ε^2 / 64 by positivity)
  have hcomp : ∀ᶠ n : ℕ in atTop,
      8 * Real.exp (-(ε ^ 2) * (n : ℝ) / (32 * (coolingBeta n) ^ 2)) ≤
        8 * (1 / (n : ℝ)^2) := by
    filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpow : 64 * (logScale n)^15 < ε^2 * (n : ℝ) := by
      have h := (div_lt_iff₀ hnpos).mp hn
      nlinarith
    have hbeta : (coolingBeta n)^2 = (logScale n)^14 := by
      simp only [coolingBeta]
      ring
    have hβpos : 0 < coolingBeta n := cooling_beta_pos n
    have harg : -(ε ^ 2) * (n : ℝ) / (32 * (coolingBeta n)^2) ≤ -(2 * logScale n) := by
      apply (div_le_iff₀ (by positivity)).2
      rw [hbeta]
      nlinarith [hpow]
    have hlogle : Real.log (n : ℝ) ≤ logScale n := by
      unfold logScale
      apply Real.log_le_log hnpos
      have := Real.exp_pos (1 : ℝ)
      linarith
    have hexp : Real.exp (-(ε ^ 2) * (n : ℝ) / (32 * (coolingBeta n)^2)) ≤ 1 / (n : ℝ)^2 := by
      calc
        _ ≤ Real.exp (-(2 * Real.log (n : ℝ))) := by
          apply Real.exp_le_exp.mpr
          linarith
        _ = 1 / (n : ℝ)^2 := by
          rw [Real.exp_neg]
          have he : Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ)^2 := by
            simpa only [Nat.cast_ofNat, Real.exp_log hnpos] using (Real.exp_nat_mul (Real.log (n : ℝ)) 2)
          rw [he, one_div]
    exact mul_le_mul_of_nonneg_left hexp (by norm_num)
  have hsum : Summable (fun n : ℕ => 8 * (1 / (n : ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 8
  apply hsum.of_norm_bounded_eventually_nat
  filter_upwards [hcomp] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 8 * Real.exp (-(ε ^ 2) * (n : ℝ) / (32 * (coolingBeta n)^2)) by positivity)]
  exact hn

/-- (5.21), summability and Borel–Cantelli on the entire cooling sequence,
followed by countably many roots. This is NOT inferred from fixed β alone. -/
theorem soft_cooling_fluctuations_of_concentration
    (hconcentration : SoftConcentrationBound) (p : ℝ) :
    ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex,
      Tendsto (fun n : ℕ =>
        (softLog ω v n (coolingBeta n) - meanSoftLog p n (coolingBeta n)) / (n : ℝ))
        atTop (nhds 0) := by
  exact soft_fluctuations_of_summable_tails hconcentration coolingBeta cooling_beta_pos
    cooling_concentration_tail_summable p

/-- Deterministic mean convergence plus centered cooling fluctuations. -/
theorem soft_cooling_ae_of_mean_fluctuations (p F : ℝ)
    (hmean : Tendsto (fun n : ℕ => meanSoftLog p n (coolingBeta n) / (n : ℝ))
      atTop (nhds F))
    (hfluctuations : ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex,
      Tendsto (fun n : ℕ =>
        (softLog ω v n (coolingBeta n) - meanSoftLog p n (coolingBeta n)) / (n : ℝ))
        atTop (nhds 0)) :
    ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex, RootCoolingLimit ω v F := by
  filter_upwards [hfluctuations] with ω hω
  intro v
  have h := (hω v).add hmean
  simpa only [RootCoolingLimit, sub_div, sub_add_cancel, zero_add] using h

end Q23
#print axioms Q23.soft_cooling_ae_of_mean_fluctuations
