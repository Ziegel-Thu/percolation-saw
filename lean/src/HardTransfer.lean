import HardWindow

open Filter
open scoped Topology
namespace Q23

/-- §6.2: every-window large coefficients, the explicit forward shift and
prefix counting yield the ordinary full-sequence logarithmic limit. -/
theorem hard_log_limit_of_window (ω : Environment) (v : Vertex) (F : ℝ)
    (hv : inInfiniteCluster ω v) (hc : RootCoolingLimit ω v F)
    (hw : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m : ℕ, m ∈ hardLengthWindow C n ∧ 1 ≤ sigma ω v m ∧
        softLog ω v n (coolingBeta n) - Real.log 4 -
          Real.log (2 * (hardWindowRadius C n : ℝ) + 1) ≤
            Real.log (sigma ω v m : ℝ)) :
    Tendsto (hardLogRate ω v) atTop (nhds F) := by
  classical
  obtain ⟨C, hC, hw⟩ := hw
  have hC0 : 0 ≤ C := by linarith
  let P : ℕ → ℕ → Prop := fun N m =>
    m ∈ hardLengthWindow C (shiftedWindowCenter N) ∧ 1 ≤ sigma ω v m ∧
      softLog ω v (shiftedWindowCenter N) (coolingBeta (shiftedWindowCenter N)) -
          Real.log 4 - Real.log (2 * (hardWindowRadius C (shiftedWindowCenter N) : ℝ) + 1) ≤
        Real.log (sigma ω v m : ℝ)
  have hex : ∀ᶠ N : ℕ in atTop, ∃ m, P N m :=
    hard_shifted_center_tendsto.eventually hw
  let m : ℕ → ℕ := fun N => if h : ∃ j, P N j then Classical.choose h else 0
  have hm : ∀ᶠ N : ℕ in atTop, P N (m N) := by
    filter_upwards [hex] with N h
    dsimp [m]
    rw [dif_pos h]
    exact Classical.choose_spec h
  have hsel := hard_shifted_window_selection C hC0 m (hm.mono fun _ h => h.1)
  have hratio := hard_shifted_center_ratio
  have hsoft : Tendsto (fun N : ℕ =>
      softLog ω v (shiftedWindowCenter N) (coolingBeta (shiftedWindowCenter N)) /
        (shiftedWindowCenter N : ℝ)) atTop (nhds F) :=
    hc.comp hard_shifted_center_tendsto
  have hwindow := (hard_window_log_size_sublinear C hC0).comp hard_shifted_center_tendsto
  have hconst : Tendsto (fun N : ℕ => Real.log 4 / (shiftedWindowCenter N : ℝ))
      atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).comp hard_shifted_center_tendsto
  let lower : ℕ → ℝ := fun N =>
    (softLog ω v (shiftedWindowCenter N) (coolingBeta (shiftedWindowCenter N)) /
        (shiftedWindowCenter N : ℝ) - Real.log 4 / (shiftedWindowCenter N : ℝ) -
        Real.log (2 * (hardWindowRadius C (shiftedWindowCenter N) : ℝ) + 1) /
          (shiftedWindowCenter N : ℝ)) *
      ((shiftedWindowCenter N : ℝ) / (N : ℝ)) -
      Real.log 3 * (((m N - N : ℕ) : ℝ) / (N : ℝ))
  have hlower : Tendsto lower atTop (nhds F) := by
    have h := ((hsoft.sub hconst).sub hwindow).mul hratio |>.sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.log 3) atTop
        (nhds (Real.log 3))).mul hsel.2.1)
    simpa [lower] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hc
  · filter_upwards [hm, hsel.1, eventually_ge_atTop 1] with N hmN hNm hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hcN : 0 < shiftedWindowCenter N := by
      simp only [shiftedWindowCenter]
      omega
    have hcr : (shiftedWindowCenter N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcN)
    have hsN : (0 : ℝ) < (sigma ω v N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (sigma_pos_of_infinite ω v N hv))
    have hsm : (0 : ℝ) < (sigma ω v (m N) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hmN.2.1)
    have hpref : (sigma ω v (m N) : ℝ) ≤
        (3 : ℝ) ^ (m N - N) * (sigma ω v N : ℝ) := by
      exact_mod_cast sigma_prefix_bound ω v (m N) N hN hNm
    have hlog := Real.log_le_log hsm hpref
    rw [Real.log_mul (by positivity : (3 : ℝ) ^ (m N - N) ≠ 0) (ne_of_gt hsN),
      Real.log_pow] at hlog
    have hbound :
        softLog ω v (shiftedWindowCenter N) (coolingBeta (shiftedWindowCenter N)) -
            Real.log 4 - Real.log (2 * (hardWindowRadius C (shiftedWindowCenter N) : ℝ) + 1) -
            (m N - N : ℕ) * Real.log 3 ≤ Real.log (sigma ω v N : ℝ) := by
      have hco := hmN.2.2
      linarith
    have hdiv := div_le_div_of_nonneg_right hbound (le_of_lt hNr)
    dsimp [lower, hardLogRate]
    convert hdiv using 1 <;> field_simp [hcr, ne_of_gt hNr]
  · filter_upwards [] with N
    have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hs : (0 : ℝ) < (sigma ω v N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (sigma_pos_of_infinite ω v N hv))
    have hpart := soft_partition_ge_sigma ω v N (coolingBeta N)
    exact div_le_div_of_nonneg_right (Real.log_le_log hs hpart) hNr

/-- Exponentiating the logarithmic limit gives the stated real root limit. -/
theorem hard_root_limit_of_log (ω : Environment) (v : Vertex) (F : ℝ)
    (hv : inInfiniteCluster ω v)
    (hl : Tendsto (hardLogRate ω v) atTop (nhds F)) :
    Tendsto (hardRootRate ω v) atTop (nhds (Real.exp F)) := by
  have hexp := hl.rexp
  apply hexp.congr'
  filter_upwards [] with n
  have hs : 0 < sigma ω v n := lt_of_lt_of_le Nat.zero_lt_one
    (sigma_pos_of_infinite ω v n hv)
  have hs' : (0 : ℝ) < (sigma ω v n : ℝ) := by exact_mod_cast hs
  simpa [hardLogRate, hardRootRate, div_eq_mul_inv] using
    (Real.rpow_def_of_pos hs' (1 / (n : ℝ))).symm

end Q23
#print axioms Q23.hard_log_limit_of_window
#print axioms Q23.hard_root_limit_of_log
