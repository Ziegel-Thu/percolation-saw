import RepairBandSupply
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Filter
open scoped Topology
namespace Q23.Repair

/-- The three deterministic inner radii in Corollary 4.2. -/
def threeBandInnerRadius (T i : ℕ) : ℕ := 2 + i * (T + 3)

/-- §4.3: choose B₀ BEFORE invoking the random supply, at auxiliary size n³. -/
theorem band_parameters_eventually :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ᶠ n : ℕ in atTop,
      2 ≤ bandCircleCount n ∧ 2 ≤ bandRailCount n ∧
      ((bandCircleCount n + bandRailCount n : ℕ) : ℝ) ≤
        B₀ * Real.log ((n : ℝ) + 2) := by
  have hbase : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨9828 / Real.log 3 + 4720, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [ht.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hnlog hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmon : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log hnR (by linarith)
  have hlogpow : Real.log ((n : ℝ) ^ 3) ≤ 3 * Real.log ((n : ℝ) + 2) := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hnat : (Nat.log 3 (n ^ 3) : ℝ) ≤
      Real.log ((n : ℝ) ^ 3) / Real.log 3 := by
    have h := Real.natLog_le_logb (n ^ 3) 3
    rw [Real.logb] at h
    push_cast at h
    exact h
  have hbound : (Nat.log 3 (n ^ 3) : ℝ) ≤
      3 * Real.log ((n : ℝ) + 2) / Real.log 3 :=
    hnat.trans (div_le_div_of_nonneg_right hlogpow hbase.le)
  have hcir : 2 ≤ bandCircleCount n := by
    unfold bandCircleCount tau diskDepth
    omega
  have hrail : 2 ≤ bandRailCount n := by
    unfold bandRailCount tau diskDepth
    omega
  refine ⟨hcir, hrail, ?_⟩
  have hcount : ((bandCircleCount n + bandRailCount n : ℕ) : ℝ) =
      3276 * (Nat.log 3 (n ^ 3) : ℝ) + 4720 := by
    simp only [bandCircleCount, bandRailCount, tau, diskDepth, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [hcount]
  have hcoef : 3276 * (Nat.log 3 (n ^ 3) : ℝ) ≤
      (9828 / Real.log 3) * Real.log ((n : ℝ) + 2) := by
    calc
      _ ≤ 3276 * (3 * Real.log ((n : ℝ) + 2) / Real.log 3) :=
        mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ (9828 / Real.log 3) * Real.log ((n : ℝ) + 2) + 4720 := by
      linarith [hcoef]
    _ ≤ _ := by nlinarith

/-- §4.3: after fixing C and the supply radius, choose a larger deterministic
support constant A, reserving the extra grid unit for protected midpoints. -/
theorem three_supply_radius_eventually (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      threeBandInnerRadius (bandExtraRadius C n) 2 ≤ n ∧
      3 * bandExtraRadius C n + 9 ≤ repairRadius A n := by
  let A : ℝ := 3 * C + 12
  refine ⟨A, by dsimp [A]; linarith, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)
      tendsto_natCast_atTop_atTop
  have hslow : Tendsto
      (fun n : ℕ => (2 * C + 1) * (Real.log ((n : ℝ) + 2)) ^ 2 / ((n : ℝ) + 2))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)).comp ht).const_mul
      (2 * C + 1)
    simpa only [one_mul, add_zero, Function.comp_apply, mul_zero, mul_div_assoc] using h
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  filter_upwards [hslow.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    hlog.eventually_ge_atTop 1, eventually_ge_atTop 20] with n hsmall hnlog hn
  have hs : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := by nlinarith
  have hnR : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdiv := (div_lt_iff₀ hp).mp hsmall
  have hc := Nat.ceil_lt_add_one
    (mul_nonneg hC.le (sq_nonneg (Real.log ((n : ℝ) + 2))))
  have hupper : (bandExtraRadius C n : ℝ) < C * (Real.log ((n : ℝ) + 2)) ^ 2 + 1 := by
    simpa only [bandExtraRadius] using hc
  have hinner : (2 : ℝ) + 2 * ((bandExtraRadius C n : ℝ) + 3) ≤ n := by
    nlinarith
  have hrepair : (3 : ℝ) * (bandExtraRadius C n : ℝ) + 9 ≤
      (repairRadius A n : ℝ) := by
    have hcoeff : (3 : ℝ) * (bandExtraRadius C n : ℝ) + 9 ≤
        A * (Real.log ((n : ℝ) + 2)) ^ 2 := by
      dsimp [A]
      nlinarith
    exact hcoeff.trans (Nat.le_ceil _)
  constructor
  · change 2 + 2 * (bandExtraRadius C n + 3) ≤ n
    exact_mod_cast hinner
  · exact_mod_cast hrepair

end Q23.Repair

#print axioms Q23.Repair.band_parameters_eventually
#print axioms Q23.Repair.three_supply_radius_eventually
