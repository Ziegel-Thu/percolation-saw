import RepairFiniteSizeData
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Q23.RepairPercolation.FiniteSize

/-- The new local lower-bound calculus step, NOT the old block-to-exponential
upper-bound scalar theorem. Differentiate p/(1-p)*(1-f p), whose derivative is
nonpositive. No division by the probability or 1-f is permitted. -/
theorem integrated_lower_comparison
    (q r : ℝ) (hq0 : 0 < q) (hqr : q < r) (hr1 : r < 1)
    (f df : ℝ → ℝ) (hqf : 0 ≤ f q) (hc : ContinuousOn f (Set.Icc q r))
    (hd : ∀ p ∈ Set.Ioo q r, HasDerivAt f (df p) p)
    (hineq : ∀ p ∈ Set.Ioo q r, 1 - f p ≤ p * (1 - p) * df p) :
    (r - q) / (r * (1 - q)) ≤ f r := by
  let g : ℝ → ℝ := fun p => p / (1 - p) * (1 - f p)
  let g' : ℝ → ℝ := fun p => ((1 - f p) - p * (1 - p) * df p) / (1 - p)^2
  have hgcont : ContinuousOn g (Set.Icc q r) := by
    dsimp [g]
    apply (continuousOn_id.div (continuousOn_const.sub continuousOn_id) ?_).mul
      (continuousOn_const.sub hc)
    intro x hx
    change 1 - x ≠ 0
    have : x < 1 := lt_of_le_of_lt hx.2 hr1
    linarith
  have hgderiv (p : ℝ) (hp : p ∈ Set.Ioo q r) : HasDerivAt g (g' p) p := by
    have hp1 : 1 - p ≠ 0 := by linarith [hp.2]
    have hder := ((hasDerivAt_id p).div ((hasDerivAt_const p 1).sub (hasDerivAt_id p)) hp1).mul
      ((hasDerivAt_const p 1).sub (hd p hp))
    have heq : ((1 * (1-p) - p * (0-1)) / (1-p)^2 * (1 - f p) +
          (p / (1-p)) * (0 - df p)) = g' p := by
      dsimp [g']
      field_simp
      <;> ring
    change HasDerivAt g _ p at hder
    rw [← heq]
    exact hder
  have hganti : AntitoneOn g (Set.Icc q r) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc q r) hgcont
      (f' := g')
    · intro p hp
      rw [interior_Icc] at hp
      exact (hgderiv p hp).hasDerivWithinAt
    · intro p hp
      rw [interior_Icc] at hp
      dsimp [g']
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith [hineq p hp]
      · positivity
  have hg : g r ≤ g q := hganti ⟨le_rfl, hqr.le⟩ ⟨hqr.le, le_rfl⟩ hqr.le
  have hq1 : 0 < 1 - q := by linarith
  have hr0 : 0 < r := lt_trans hq0 hqr
  have hr1' : 0 < 1 - r := by linarith
  have hgq : g q ≤ q / (1 - q) := by
    dsimp [g]
    have hh : 0 ≤ q / (1 - q) := div_nonneg hq0.le hq1.le
    nlinarith
  have hb : r / (1 - r) * (1 - f r) ≤ q / (1 - q) := le_trans hg hgq
  have hq0' : 0 < r * (1 - q) := mul_pos hr0 hq1
  apply (div_le_iff₀ hq0').2
  rw [div_mul_eq_mul_div] at hb
  have hb' := (div_le_div_iff₀ hr1' hq1).mp hb
  nlinarith

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.integrated_lower_comparison
