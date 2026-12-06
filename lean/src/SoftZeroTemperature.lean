import SoftFreeEnergy
import SoftNonneg
import RepairPercolation

open Filter MeasureTheory
open scoped Topology
namespace Q23

/-- Nonnegativity uses the positive-probability supercritical infinite-root
event and the fixed-temperature limit, never a conditioned environment law.
The positive-count interfaces are closed hard-stream lemmas. Interface A is
actually supplied by RepairPercolation; its still-pending proof dependencies
remain visible in the axiom audit, rather than being treated as external axioms. -/
theorem soft_freeEnergy_nonneg_of_fixed_limit
    (hfixed : SoftFixedTemperatureLimit)
    (p : ℝ) (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    ∀ β : ℝ, 0 < β → 0 ≤ softFreeEnergy p β := by
  intro β hβ
  exact soft_freeEnergy_nonneg_of_positive_cluster hfixed p
    (origin_infiniteCluster_measure_ne_zero p hp_lower hp_upper) β hβ

/-- Order bounds and the integer-cofinal infimum identity (5.17), for the
actual positive-temperature infimum defined in SoftCore. -/
theorem soft_zero_temperature_order
    (hestimates : SoftMeanEstimates) (hmean : SoftMeanLimitData)
    (p : ℝ) (hnonneg : ∀ β : ℝ, 0 < β → 0 ≤ softFreeEnergy p β) :
    zeroTemperatureFreeEnergy p ∈ Set.Icc 0 (Real.log 3) ∧
    zeroTemperatureFreeEnergy p =
      sInf {x : ℝ | ∃ j : ℕ, 1 ≤ j ∧ x = softFreeEnergy p (j : ℝ)} := by
  have hmono : ∀ β₁ β₂ : ℝ, 0 < β₁ → β₁ ≤ β₂ →
      softFreeEnergy p β₂ ≤ softFreeEnergy p β₁ := by
    intro β₁ β₂ hβ₁ hβ₁₂
    have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ₁₂
    apply le_of_tendsto_of_tendsto (hmean.1 p β₂ hβ₂) (hmean.1 p β₁ hβ₁)
    exact Filter.Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (hestimates.2 p β₁ β₂ hβ₁ hβ₁₂ n) (Nat.cast_nonneg n)
  have hupper : ∀ β : ℝ, 0 < β → softFreeEnergy p β ≤ Real.log 3 := by
    intro β hβ
    have hInvN : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hupperlim : Tendsto (fun n : ℕ => Real.log 3 + Real.log 4 * (n : ℝ)⁻¹)
        atTop (nhds (Real.log 3)) := by
      simpa using (tendsto_const_nhds.add (hInvN.const_mul (Real.log 4)))
    apply le_of_tendsto_of_tendsto (hmean.1 p β hβ) hupperlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hn)
    have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h := (hestimates.1 p β hβ n hn).2
    have h' : meanSoftLog p n β ≤ Real.log 4 + (n : ℝ) * Real.log 3 := by nlinarith
    calc
      meanSoftLog p n β / (n : ℝ) ≤ (Real.log 4 + (n : ℝ) * Real.log 3) / (n : ℝ) :=
        div_le_div_of_nonneg_right h' hnpos.le
      _ = Real.log 3 + Real.log 4 * (n : ℝ)⁻¹ := by
        field_simp
        ring
  let S : Set ℝ := softFreeEnergy p '' Set.Ioi 0
  let T : Set ℝ := {x : ℝ | ∃ j : ℕ, 1 ≤ j ∧ x = softFreeEnergy p (j : ℝ)}
  have hS : S.Nonempty := ⟨softFreeEnergy p 1, ⟨1, by norm_num, rfl⟩⟩
  have hT : T.Nonempty := ⟨softFreeEnergy p 1, ⟨1, by norm_num, by simp⟩⟩
  have hbS : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro x ⟨β, hβ, rfl⟩
    exact hnonneg β hβ
  have hbT : BddBelow T := by
    refine ⟨0, ?_⟩
    rintro x ⟨j, hj, rfl⟩
    apply hnonneg
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hj)
  have hsub : T ⊆ S := by
    rintro x ⟨j, hj, rfl⟩
    refine ⟨(j : ℝ), ?_, rfl⟩
    change (0 : ℝ) < (j : ℝ)
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hj)
  change sInf S ∈ Set.Icc 0 (Real.log 3) ∧ sInf S = sInf T
  constructor
  · constructor
    · exact le_csInf hS (by rintro x ⟨β, hβ, rfl⟩; exact hnonneg β hβ)
    · exact (csInf_le hbS (show softFreeEnergy p 1 ∈ S from ⟨1, by norm_num, rfl⟩)).trans
        (hupper 1 (by norm_num))
  · apply le_antisymm
    · exact csInf_le_csInf hbS hT hsub
    · apply le_csInf hS
      rintro x ⟨β, hβ, rfl⟩
      obtain ⟨j, hj⟩ := exists_nat_gt β
      have hjpos : 1 ≤ j := by
        have hj' : (0 : ℝ) < j := lt_trans hβ hj
        exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hj'.ne')
      exact (csInf_le hbT (show softFreeEnergy p (j : ℝ) ∈ T from ⟨j, hjpos, rfl⟩)).trans
        (hmono β (j : ℝ) hβ hj.le)

theorem soft_zero_temperature_bounds (p : ℝ)
    (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    zeroTemperatureFreeEnergy p ∈ Set.Icc 0 (Real.log 3) :=
  (soft_zero_temperature_order soft_mean_estimates soft_mean_limits p
    (soft_freeEnergy_nonneg_of_fixed_limit soft_fixed_temperature_limits p hp_lower hp_upper)).1

theorem zeroTemperatureFreeEnergy_eq_nat_inf (p : ℝ)
    (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    zeroTemperatureFreeEnergy p =
      sInf {x : ℝ | ∃ j : ℕ, 1 ≤ j ∧ x = softFreeEnergy p (j : ℝ)} :=
  (soft_zero_temperature_order soft_mean_estimates soft_mean_limits p
    (soft_freeEnergy_nonneg_of_fixed_limit soft_fixed_temperature_limits p hp_lower hp_upper)).2

end Q23
#print axioms Q23.soft_zero_temperature_order
#print axioms Q23.soft_freeEnergy_nonneg_of_fixed_limit
#print axioms Q23.soft_zero_temperature_bounds
#print axioms Q23.zeroTemperatureFreeEnergy_eq_nat_inf
