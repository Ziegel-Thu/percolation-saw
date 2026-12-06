import HardCounting
import HardScales

open Filter
open scoped Topology
namespace Q23

/-- High-defect mass as a sum over the actual finite path set. -/
noncomputable def hardHighMass (ω : Environment) (v : Vertex) (n : ℕ) : ℝ :=
  ∑ γ : SAW v n, if hardDefectCutoff n < (defectEdges ω γ).card then
    Real.exp (-coolingBeta n * ((defectEdges ω γ).card : ℝ)) else 0

/-- Equation (6.8), uniformly in the environment and root. -/
theorem hard_high_mass_small :
    ∀ᶠ n : ℕ in atTop, ∀ (ω : Environment) (v : Vertex),
      hardHighMass ω v n ≤ Real.exp (-2 * (n : ℝ)) := by
  have hscale : ∀ᶠ n : ℕ in atTop, (5 : ℝ) ≤ logScale n :=
    hard_logScale_tendsto.eventually (eventually_ge_atTop 5)
  filter_upwards [hscale, eventually_ge_atTop 4] with n hL hn ω v
  classical
  have hn1 : 1 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hLpos : 0 < logScale n := hard_logScale_pos n
  have hweight : ∀ γ : SAW v n,
      (if hardDefectCutoff n < (defectEdges ω γ).card then
        Real.exp (-coolingBeta n * ((defectEdges ω γ).card : ℝ)) else 0) ≤
          Real.exp (-(n : ℝ) * logScale n) := by
    intro γ
    split_ifs with hk
    · apply Real.exp_le_exp.mpr
      have hk' : (hardDefectCutoff n : ℝ) + 1 ≤ ((defectEdges ω γ).card : ℝ) := by
        exact_mod_cast hk
      have hdiv : (n : ℝ) / (logScale n)^6 ≤ ((defectEdges ω γ).card : ℝ) :=
        (hard_defect_cutoff_succ_gt n).le.trans hk'
      have hprod := mul_le_mul_of_nonneg_left hdiv (pow_nonneg hLpos.le 7)
      have heq : (logScale n)^7 * ((n : ℝ) / (logScale n)^6) =
          (n : ℝ) * logScale n := by
        field_simp
        <;> ring
      rw [heq] at hprod
      unfold coolingBeta
      nlinarith
    · exact (Real.exp_pos _).le
  have hcard_nat : Fintype.card (SAW v n) ≤ 4 * 3^n :=
    (saw_card_bound v n hn1).trans
      (Nat.mul_le_mul_left 4 (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)))
  have hcard : (Fintype.card (SAW v n) : ℝ) ≤ 4 * (3 : ℝ)^n := by
    exact_mod_cast hcard_nat
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hpow : (3 : ℝ)^n ≤ Real.exp ((n : ℝ) * 2) := by
    calc
      (3 : ℝ)^n ≤ (Real.exp 2)^n := pow_le_pow_left₀ (by norm_num) hthree n
      _ = Real.exp ((n : ℝ) * 2) := (Real.exp_nat_mul 2 n).symm
  have hfour : (4 : ℝ) ≤ Real.exp (n : ℝ) := by
    have h := Real.add_one_le_exp (n : ℝ)
    linarith
  have hcount : (Fintype.card (SAW v n) : ℝ) ≤ Real.exp ((n : ℝ) * 3) := by
    calc
      (Fintype.card (SAW v n) : ℝ) ≤ 4 * (3 : ℝ)^n := hcard
      _ ≤ Real.exp (n : ℝ) * Real.exp ((n : ℝ) * 2) :=
        mul_le_mul hfour hpow (pow_nonneg (by norm_num) _) (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * 3) := by rw [← Real.exp_add]; congr 1 <;> ring
  calc
    hardHighMass ω v n ≤
        (Fintype.card (SAW v n) : ℝ) * Real.exp (-(n : ℝ) * logScale n) := by
          unfold hardHighMass
          calc
            _ ≤ ∑ _γ : SAW v n, Real.exp (-(n : ℝ) * logScale n) :=
              Finset.sum_le_sum (by intro γ _; exact hweight γ)
            _ = _ := by simp
    _ ≤ Real.exp ((n : ℝ) * 3) * Real.exp (-(n : ℝ) * logScale n) :=
      mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ ≤ Real.exp (-2 * (n : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith

end Q23
#print axioms Q23.hard_high_mass_small
