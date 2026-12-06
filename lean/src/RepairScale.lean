import RepairData

open Filter
open scoped Topology
namespace Q23.Repair

/-- Fixed deterministic budget for vertices and inner edges of one box.
The radius is fixed BEFORE the n³ auxiliary-size check, as in §4.3. -/
noncomputable def boxBudgetSize (A : ℝ) (n : ℕ) : ℕ :=
  8 * (repairRadius A n + 1) ^ 2

/-- The ceiling error is absorbed after the support radius has been fixed. -/
private theorem boxBudgetSize_log_fourth (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (boxBudgetSize A n : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 4 := by
  refine ⟨8 * (A + 2)^2, by nlinarith [sq_nonneg A], ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [ht.eventually_ge_atTop 1] with n hn
  have hs : 1 ≤ (Real.log ((n : ℝ) + 2))^2 := by nlinarith
  have hc := Nat.ceil_lt_add_one (mul_nonneg hA.le (sq_nonneg (Real.log ((n : ℝ) + 2))))
  have hr : (repairRadius A n : ℝ) + 1 ≤ (A + 2) * (Real.log ((n : ℝ) + 2))^2 := by
    unfold repairRadius
    nlinarith
  have hz : 0 ≤ (repairRadius A n : ℝ) + 1 := by positivity
  have hp := sq_le_sq₀ hz (by positivity : 0 ≤ (A + 2) * (Real.log ((n : ℝ) + 2))^2)
  have hsq := hp.mpr hr
  unfold boxBudgetSize
  push_cast
  nlinarith [hsq]

/-- Even the fourth power of the logarithm is negligible against a quadratic. -/
private theorem log_four_shift_tendsto (C : ℝ) :
    Tendsto (fun n : ℕ => C * (Real.log ((n : ℝ) + 2)) ^ 4 / ((n : ℝ) + 2) ^ 2)
      atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (show (0 : ℝ) < 2 by norm_num)).tendsto_div_nhds_zero
  norm_num at h
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)
      tendsto_natCast_atTop_atTop
  have hh := (h.comp ht).const_mul C
  simpa only [mul_zero, mul_div_assoc, Function.comp_apply] using hh

private theorem eventually_log_four_le (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log ((n : ℝ) + 2)) ^ 4 ≤ (n : ℝ) ^ 2 / 4 := by
  have h := (log_four_shift_tendsto C).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))
  filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hp : (0 : ℝ) < ((n : ℝ) + 2)^2 := by positivity
  have hbound := (div_lt_iff₀ hp).mp hn
  have hs : ((n : ℝ) + 2)^2 ≤ 4 * (n : ℝ)^2 := by nlinarith
  nlinarith

/-- Elementary arithmetic transferring a quadratic bound to (4.1). -/
private theorem auxiliary_size_of_quadratic (n M : ℕ) (hn : 8 ≤ n)
    (hM : (M : ℝ) ≤ (n : ℝ)^2 / 4) :
    3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * M + 2 ≤ n ^ 3 := by
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn1 : (2 * (n : ℝ) + 1) ≤ 3 * n := by linarith
  have hnmul := mul_le_mul_of_nonneg_right hn1 hM0
  have hnM := mul_le_mul_of_nonneg_left hM (show (0 : ℝ) ≤ 3 * n by positivity)
  have hn2 : (n : ℝ)^2 ≥ 64 := by nlinarith
  have hn3 : (n : ℝ)^3 ≥ 8 * (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ) - 8)]
  have hh : (2 : ℝ) * n + 2 ≤ (n : ℝ)^3 / 4 := by nlinarith
  have hreal : (2 : ℝ) * n + (2 * (n : ℝ) + 1) * M + 2 ≤ (n : ℝ)^3 := by
    nlinarith
  constructor
  · have hreal3 : (3 : ℝ) ≤ (n : ℝ)^3 := by nlinarith
    exact_mod_cast hreal3
  · exact_mod_cast hreal

/-- Pure deterministic scale estimates behind (4.1), with no geometry or
probability premises. Constants may depend on the already fixed A only. -/
theorem repairScale_estimates (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (boxBudgetSize A n : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 4 ∧
      3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 ≤ n ^ 3 := by
  obtain ⟨C, hC, hbudget⟩ := boxBudgetSize_log_fourth A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbudget, eventually_log_four_le C, eventually_ge_atTop 8] with n hb hl hn
  exact ⟨hb, auxiliary_size_of_quadratic n (boxBudgetSize A n) hn (hb.trans hl)⟩

end Q23.Repair

#print axioms Q23.Repair.repairScale_estimates
