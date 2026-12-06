import FoundationInterfaces

open Filter
open scoped Topology
namespace Q23

/-- The logarithmic scale is in fact at least one, including at zero. -/
theorem hard_logScale_one_le (n : ℕ) : 1 ≤ logScale n := by
  unfold logScale
  simpa only [Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_left (Nat.cast_nonneg n : (0 : ℝ) ≤ n))

/-- Positivity needed to use the powers of the scale as denominators. -/
theorem hard_logScale_pos (n : ℕ) : 0 < logScale n := by
  exact lt_of_lt_of_le (by norm_num) (hard_logScale_one_le n)

/-- The logarithmic scale diverges along the full natural sequence. -/
theorem hard_logScale_tendsto : Tendsto logScale atTop atTop := by
  unfold logScale
  exact Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop (Real.exp 1) tendsto_natCast_atTop_atTop)

/-- The floor is on the lower side of `n / Lₙ⁶`. -/
theorem hard_defect_cutoff_le (n : ℕ) :
    (hardDefectCutoff n : ℝ) ≤ (n : ℝ) / (logScale n)^6 := by
  unfold hardDefectCutoff
  exact Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (pow_nonneg (hard_logScale_pos n).le _))

/-- The successor of the cutoff is strictly above `n / Lₙ⁶`, as used in (6.8). -/
theorem hard_defect_cutoff_succ_gt (n : ℕ) :
    (n : ℝ) / (logScale n)^6 < (hardDefectCutoff n : ℝ) + 1 := by
  unfold hardDefectCutoff
  exact Nat.lt_floor_add_one _

/-- Equation (6.5), with the ceiling's additive error retained. -/
theorem hard_window_radius_bound (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    0 ≤ (hardWindowRadius C n : ℝ) ∧
      (hardWindowRadius C n : ℝ) ≤ C * (n : ℝ) / (logScale n)^2 + 1 := by
  have hL : 0 < logScale n := hard_logScale_pos n
  have hfloor : (hardDefectCutoff n : ℝ) ≤ (n : ℝ) / (logScale n)^6 :=
    hard_defect_cutoff_le n
  have hprod : 0 ≤ C * (hardDefectCutoff n : ℝ) * (logScale n)^4 := by positivity
  constructor
  · exact Nat.cast_nonneg _
  · calc
      (hardWindowRadius C n : ℝ) ≤
          C * (hardDefectCutoff n : ℝ) * (logScale n)^4 + 1 := by
            unfold hardWindowRadius
            exact (Nat.ceil_lt_add_one hprod).le
      _ ≤ C * ((n : ℝ) / (logScale n)^6) * (logScale n)^4 + 1 := by
            gcongr
      _ = C * (n : ℝ) / (logScale n)^2 + 1 := by
            field_simp

/-- The window radius is `o(n)` for each fixed finite nonnegative `C`. -/
theorem hard_window_radius_sublinear (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => (hardWindowRadius C n : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
  have hInvL : Tendsto (fun n : ℕ => (logScale n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hard_logScale_tendsto
  have hInvN : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hUpper : Tendsto (fun n : ℕ => C / (logScale n)^2 + (n : ℝ)⁻¹)
      atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using ((hInvL.pow 2).const_mul C).add hInvN
  apply squeeze_zero' _ _ hUpper
  · exact Filter.Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hb := (hard_window_radius_bound C hC n).2
    apply (div_le_iff₀ hn').2
    have hL : logScale n ≠ 0 := (hard_logScale_pos n).ne'
    calc
      (hardWindowRadius C n : ℝ) ≤ C * (n : ℝ) / (logScale n)^2 + 1 := hb
      _ = (C / (logScale n)^2 + (n : ℝ)⁻¹) * (n : ℝ) := by
        field_simp
        <;> ring

/-- The window is the closed interval with the stated truncated lower end. -/
theorem hard_length_window_mem (C : ℝ) (n m : ℕ) :
    m ∈ hardLengthWindow C n ↔
      n - hardWindowRadius C n ≤ m ∧ m ≤ n + hardWindowRadius C n := by
  simp [hardLengthWindow]

/-- The window contains at most `2sₙ+1` integers, even at small `n`. -/
theorem hard_length_window_card_le (C : ℝ) (n : ℕ) :
    (hardLengthWindow C n).card ≤ 2 * hardWindowRadius C n + 1 := by
  simp only [hardLengthWindow, Nat.card_Icc]
  omega

/-- The logarithmic cost of the number of possible lengths is `o(n)`. -/
theorem hard_window_log_size_sublinear (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ =>
      Real.log (2 * (hardWindowRadius C n : ℝ) + 1) / (n : ℝ))
      atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    change Tendsto ((fun x : ℝ => Real.log x / x) ∘ (fun n : ℕ => (n : ℝ))) atTop (nhds 0)
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hUpper : Tendsto (fun n : ℕ => Real.log 3 / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (hinv.const_mul (Real.log 3)).add hlog
  apply squeeze_zero' _ _ hUpper
  · exact Filter.Eventually.of_forall fun n =>
      div_nonneg (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (hardWindowRadius C n); linarith))
        (Nat.cast_nonneg n)
  · filter_upwards [eventually_gt_atTop 0,
      (hard_window_radius_sublinear C hC).eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn hr
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : (hardWindowRadius C n : ℝ) ≤ n := by
      have := (div_lt_iff₀ hn').mp hr
      linarith
    have hs0 : (0 : ℝ) ≤ hardWindowRadius C n := Nat.cast_nonneg _
    have hlogle : Real.log (2 * (hardWindowRadius C n : ℝ) + 1) ≤ Real.log (3 * (n : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    apply (div_le_iff₀ hn').2
    calc
      Real.log (2 * (hardWindowRadius C n : ℝ) + 1) ≤ Real.log (3 * (n : ℝ)) := hlogle
      _ = (Real.log 3 / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) := by
        rw [Real.log_mul (by norm_num) hn'.ne']
        field_simp
        <;> ring

/-- The forward-shifted centers go to infinity. -/
theorem hard_shifted_center_tendsto : Tendsto shiftedWindowCenter atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) tendsto_id
  simp [shiftedWindowCenter]

/-- The forward shift does not change the asymptotic scale, (6.11). -/
theorem hard_shifted_center_ratio :
    Tendsto (fun N : ℕ => (shiftedWindowCenter N : ℝ) / (N : ℝ))
      atTop (nhds 1) := by
  have hInvL : Tendsto (fun n : ℕ => (logScale n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hard_logScale_tendsto
  have hInvN : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hShift : Tendsto (fun n : ℕ => ((⌈(n : ℝ) / logScale n⌉₊ : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
    apply squeeze_zero' _ _ (by simpa using hInvL.add hInvN)
    · exact Filter.Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hb := (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) (hard_logScale_pos n).le)).le
      apply (div_le_iff₀ hn').2
      have hL : logScale n ≠ 0 := (hard_logScale_pos n).ne'
      calc
        ((⌈(n : ℝ) / logScale n⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) / logScale n + 1 := hb
        _ = ((logScale n)⁻¹ + (n : ℝ)⁻¹) * (n : ℝ) := by
          field_simp
          <;> ring
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).add hShift
  have heq : (fun N : ℕ => (shiftedWindowCenter N : ℝ) / (N : ℝ)) =ᶠ[atTop]
      (fun N : ℕ => 1 + ((⌈(N : ℝ) / logScale N⌉₊ : ℕ) : ℝ) / (N : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    simp [shiftedWindowCenter, add_div, hn']
  exact (tendsto_congr' heq).2 (by simpa using hs)

/-- The shifted radius is negligible even compared with the forward shift
`N / L_N`, as in the display following (6.11). -/
theorem hard_shifted_radius_small (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun N : ℕ =>
      (hardWindowRadius C (shiftedWindowCenter N) : ℝ) /
        ((N : ℝ) / logScale N)) atTop (nhds 0) := by
  have hInvL : Tendsto (fun n : ℕ => (logScale n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hard_logScale_tendsto
  have hLoverN : Tendsto (fun n : ℕ => logScale n / (n : ℝ)) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-Real.exp 1) 1 (by norm_num)).comp
      (tendsto_atTop_add_const_right atTop (Real.exp 1)
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
    convert h using 1
    ext n
    simp [Function.comp_def, logScale]
  have hUpper : Tendsto (fun n : ℕ =>
      C * ((shiftedWindowCenter n : ℝ) / (n : ℝ)) * (logScale n)⁻¹ +
        logScale n / (n : ℝ)) atTop (nhds 0) := by
    simpa [mul_assoc] using ((hard_shifted_center_ratio.mul hInvL).const_mul C).add hLoverN
  apply squeeze_zero' _ _ hUpper
  · exact Filter.Eventually.of_forall (fun n =>
      div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (hard_logScale_pos n).le))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hL : 0 < logScale n := hard_logScale_pos n
    have hLc : 0 < logScale (shiftedWindowCenter n) := hard_logScale_pos _
    have hnc : n ≤ shiftedWindowCenter n := by simp [shiftedWindowCenter]
    have hLle : logScale n ≤ logScale (shiftedWindowCenter n) := by
      unfold logScale
      apply Real.log_le_log (by positivity)
      have hnc' : (n : ℝ) ≤ shiftedWindowCenter n := Nat.cast_le.mpr hnc
      linarith
    have hsq : (logScale n)^2 ≤ (logScale (shiftedWindowCenter n))^2 := by nlinarith
    have hbound := (hard_window_radius_bound C hC (shiftedWindowCenter n)).2
    have hbound' : (hardWindowRadius C (shiftedWindowCenter n) : ℝ) ≤
        C * (shiftedWindowCenter n : ℝ) / (logScale n)^2 + 1 := by
      have hdiv : C * (shiftedWindowCenter n : ℝ) / (logScale (shiftedWindowCenter n))^2 ≤
          C * (shiftedWindowCenter n : ℝ) / (logScale n)^2 :=
        div_le_div_of_nonneg_left (mul_nonneg hC (Nat.cast_nonneg _)) (sq_pos_of_pos hL) hsq
      linarith
    have hd : 0 < (n : ℝ) / logScale n := div_pos hn' hL
    apply (div_le_iff₀ hd).2
    calc
      (hardWindowRadius C (shiftedWindowCenter n) : ℝ) ≤
          C * (shiftedWindowCenter n : ℝ) / (logScale n)^2 + 1 := hbound'
      _ = (C * ((shiftedWindowCenter n : ℝ) / (n : ℝ)) * (logScale n)⁻¹ +
          logScale n / (n : ℝ)) * ((n : ℝ) / logScale n) := by
        field_simp
        <;> ring

/-- Eventually the entire shifted window lies after the target `N`. -/
theorem shifted_window_after_target (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      N ≤ shiftedWindowCenter N - hardWindowRadius C (shiftedWindowCenter N) := by
  filter_upwards [eventually_gt_atTop 0,
    (hard_shifted_radius_small C hC).eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn hr
  have hd : (0 : ℝ) < (n : ℝ) / logScale n :=
    div_pos (Nat.cast_pos.mpr hn) (hard_logScale_pos n)
  have hrad : (hardWindowRadius C (shiftedWindowCenter n) : ℝ) < (n : ℝ) / logScale n :=
    (div_lt_one hd).mp hr
  have hceil : hardWindowRadius C (shiftedWindowCenter n) ≤ ⌈(n : ℝ) / logScale n⌉₊ := by
    exact_mod_cast hrad.le.trans (Nat.le_ceil ((n : ℝ) / logScale n))
  unfold shiftedWindowCenter at hceil ⊢
  omega

/-- Uniformly in the length selected from the shifted window, `m ≥ N`. -/
theorem hard_shifted_window_members_after_target (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      ∀ m ∈ hardLengthWindow C (shiftedWindowCenter N), N ≤ m := by
  filter_upwards [shifted_window_after_target C hC] with n hn m hm
  exact hn.trans ((hard_length_window_mem C _ m).mp hm).1

/-- Any eventual selection from the shifted window is eventually after the
 target and has the two relative limits needed in (6.12). -/
theorem hard_shifted_window_selection (C : ℝ) (hC : 0 ≤ C) (m : ℕ → ℕ)
    (hm : ∀ᶠ N : ℕ in atTop,
      m N ∈ hardLengthWindow C (shiftedWindowCenter N)) :
    (∀ᶠ N : ℕ in atTop, N ≤ m N) ∧
      Tendsto (fun N : ℕ => ((m N - N : ℕ) : ℝ) / (N : ℝ))
        atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => (m N : ℝ) / (N : ℝ))
        atTop (nhds 1) := by
  have hmge : ∀ᶠ N : ℕ in atTop, N ≤ m N := by
    filter_upwards [hm, hard_shifted_window_members_after_target C hC] with n hn ha
    exact ha (m n) hn
  have hInvL : Tendsto (fun n : ℕ => (logScale n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hard_logScale_tendsto
  have hR : Tendsto (fun n : ℕ =>
      (hardWindowRadius C (shiftedWindowCenter n) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have heq : (fun n : ℕ => (hardWindowRadius C (shiftedWindowCenter n) : ℝ) / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => ((hardWindowRadius C (shiftedWindowCenter n) : ℝ) /
          ((n : ℝ) / logScale n)) * (logScale n)⁻¹) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      have hL : logScale n ≠ 0 := (hard_logScale_pos n).ne'
      field_simp
    exact (tendsto_congr' heq).2 (by simpa using (hard_shifted_radius_small C hC).mul hInvL)
  have hUpper : Tendsto (fun n : ℕ =>
      ((shiftedWindowCenter n : ℝ) / (n : ℝ) - 1) +
        (hardWindowRadius C (shiftedWindowCenter n) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa using (hard_shifted_center_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).add hR
  have hDiff : Tendsto (fun n : ℕ => ((m n - n : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    apply squeeze_zero' _ _ hUpper
    · exact Filter.Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [hm, hmge, eventually_gt_atTop 0] with n hmem hmn hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsel := ((hard_length_window_mem C (shiftedWindowCenter n) (m n)).mp hmem).2
      have hsel' : (m n : ℝ) ≤ (shiftedWindowCenter n : ℝ) +
          (hardWindowRadius C (shiftedWindowCenter n) : ℝ) := by exact_mod_cast hsel
      rw [Nat.cast_sub hmn]
      apply (div_le_iff₀ hn').2
      calc
        (m n : ℝ) - (n : ℝ) ≤ (shiftedWindowCenter n : ℝ) +
            (hardWindowRadius C (shiftedWindowCenter n) : ℝ) - (n : ℝ) := by linarith
        _ = (((shiftedWindowCenter n : ℝ) / (n : ℝ) - 1) +
            (hardWindowRadius C (shiftedWindowCenter n) : ℝ) / (n : ℝ)) * (n : ℝ) := by
          field_simp
          <;> ring
  refine ⟨hmge, hDiff, ?_⟩
  have heq : (fun n : ℕ => (m n : ℝ) / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => ((m n - n : ℕ) : ℝ) / (n : ℝ) + 1) := by
    filter_upwards [hmge, eventually_gt_atTop 0] with n hmn hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [Nat.cast_sub hmn]
    field_simp
    <;> ring
  exact (tendsto_congr' heq).2 (by simpa using hDiff.add (tendsto_const_nhds (x := (1 : ℝ))))

end Q23

#print axioms Q23.hard_logScale_one_le
#print axioms Q23.hard_logScale_pos
#print axioms Q23.hard_logScale_tendsto
#print axioms Q23.hard_defect_cutoff_le
#print axioms Q23.hard_defect_cutoff_succ_gt
#print axioms Q23.hard_window_radius_bound
#print axioms Q23.hard_window_radius_sublinear
#print axioms Q23.hard_length_window_mem
#print axioms Q23.hard_length_window_card_le
#print axioms Q23.hard_window_log_size_sublinear
#print axioms Q23.hard_shifted_center_tendsto
#print axioms Q23.hard_shifted_center_ratio
#print axioms Q23.hard_shifted_radius_small
#print axioms Q23.shifted_window_after_target
#print axioms Q23.hard_shifted_window_members_after_target
#print axioms Q23.hard_shifted_window_selection
