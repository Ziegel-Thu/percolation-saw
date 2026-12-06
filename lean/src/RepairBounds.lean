import RepairGeometry
import RepairRestriction
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter MeasureTheory

namespace Q23.Repair

/-- The §4.4 binomial estimate is exponentially bounded uniformly in `k`.
The harmless condition `1 ≤ n` is valid eventually; in particular no division
by `k` or logarithm of `k` is used, so the result also covers `k = 0`. -/
theorem fine_fiber_absorption (C : ℝ) (D n M k : ℕ)
    (hD : 1 ≤ D) (hn : 1 ≤ n)
    (hM : (M : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 4) :
    (((D * n ^ 2).choose k * 2 ^ (k * M) : ℕ) : ℝ) ≤
      Real.exp ((C + Real.log (D : ℝ) + 2) * (k : ℝ) *
        (Real.log ((n : ℝ) + 2)) ^ 4) := by
  let L : ℝ := Real.log ((n : ℝ) + 2)
  have hDn : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hDlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hDn
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    dsimp [L]
    calc
      1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hLL4 : L ≤ L ^ 4 := le_self_pow₀ hL (by norm_num)
  have hlogtwo : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hMbound : (M : ℝ) * Real.log 2 ≤ C * L ^ 4 := by
    calc
      (M : ℝ) * Real.log 2 ≤ (M : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlogtwo (Nat.cast_nonneg M)
      _ ≤ C * L ^ 4 := by simpa [L] using hM
  have hDbound : Real.log (D : ℝ) ≤ Real.log (D : ℝ) * L ^ 4 := by
    nlinarith [mul_nonneg hDlog (sub_nonneg.mpr hL4)]
  have hbasebound : Real.log (D : ℝ) + 2 * L ≤
      (Real.log (D : ℝ) + 2) * L ^ 4 := by nlinarith
  have hsum := add_le_add hbasebound hMbound
  have hxpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hbasepos : (0 : ℝ) < (D : ℝ) * ((n : ℝ) + 2) ^ 2 := by positivity
  have hlogbase : Real.log ((D : ℝ) * ((n : ℝ) + 2) ^ 2) =
      Real.log (D : ℝ) + 2 * L := by
    rw [Real.log_mul (ne_of_gt hDpos) (ne_of_gt (pow_pos hxpos _)), Real.log_pow]
    norm_num [L]
  have hpowbase : ((D : ℝ) * ((n : ℝ) + 2) ^ 2) ^ k =
      Real.exp ((k : ℝ) * (Real.log (D : ℝ) + 2 * L)) := by
    rw [← hlogbase, Real.exp_nat_mul, Real.exp_log hbasepos]
  have hpowtwo : (2 : ℝ) ^ (k * M) =
      Real.exp ((k : ℝ) * (M : ℝ) * Real.log 2) := by
    calc
      (2 : ℝ) ^ (k * M) = Real.exp (((k * M : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = _ := by push_cast; rfl
  have hchoose : (((D * n ^ 2).choose k : ℕ) : ℝ) ≤
      ((D : ℝ) * ((n : ℝ) + 2) ^ 2) ^ k := by
    calc
      (((D * n ^ 2).choose k : ℕ) : ℝ) ≤ ((D : ℝ) * (n : ℝ) ^ 2) ^ k := by
        exact_mod_cast Nat.choose_le_pow (D * n ^ 2) k
      _ ≤ ((D : ℝ) * ((n : ℝ) + 2) ^ 2) ^ k := by
        gcongr; linarith
  calc
    (((D * n ^ 2).choose k * 2 ^ (k * M) : ℕ) : ℝ)
        ≤ ((D : ℝ) * ((n : ℝ) + 2) ^ 2) ^ k * (2 : ℝ) ^ (k * M) := by
          push_cast
          exact mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ = Real.exp ((k : ℝ) * (Real.log (D : ℝ) + 2 * L) +
          (k : ℝ) * (M : ℝ) * Real.log 2) := by rw [hpowbase, hpowtwo, Real.exp_add]
    _ ≤ Real.exp ((C + Real.log (D : ℝ) + 2) * (k : ℝ) * L ^ 4) := by
      apply Real.exp_le_exp.mpr
      calc
        (k : ℝ) * (Real.log (D : ℝ) + 2 * L) + (k : ℝ) * (M : ℝ) * Real.log 2 =
            (k : ℝ) * ((Real.log (D : ℝ) + 2 * L) + (M : ℝ) * Real.log 2) := by ring
        _ ≤ (k : ℝ) * ((Real.log (D : ℝ) + 2) * L ^ 4 + C * L ^ 4) :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)
        _ = (C + Real.log (D : ℝ) + 2) * (k : ℝ) * L ^ 4 := by ring

/-- Absorb choose(D n²,k)·2^(kM) into exp(C' k log(n+2)^4),
with deterministic constants and with the k=0 identity preserved. -/
theorem geometric_of_fine (p : ℝ) (h : FineGeometricRepairStatement p) :
    Draft.GeometricRepairStatement p := by
  obtain ⟨A, C, D, hA, hC, hD, h⟩ := h
  have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hDreal
  have hC' : C ≤ C + Real.log (D : ℝ) + 2 := by linarith
  refine ⟨A, C + Real.log (D : ℝ) + 2, hA, by linarith, ?_⟩
  filter_upwards [h] with ω hω
  filter_upwards [hω, Filter.eventually_ge_atTop 1] with n hn hn1
  intro v hv hInf
  obtain ⟨M, hM, Φ, hΦ, hfiber⟩ := hn v hv hInf
  refine ⟨Φ, ?_, ?_⟩
  · intro γ
    obtain ⟨hopen, hsupport, hlength, hzero⟩ := hΦ γ
    refine ⟨hopen, hsupport, ?_, hzero⟩
    calc
      |((Φ γ).1 : ℝ) - (n : ℝ)| ≤ ((defectEdges ω γ).card * M : ℕ) := hlength
      _ = ((defectEdges ω γ).card : ℝ) * (M : ℝ) := by push_cast; rfl
      _ ≤ ((defectEdges ω γ).card : ℝ) *
            (C * (Real.log ((n : ℝ) + 2)) ^ 4) :=
        mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
      _ ≤ ((defectEdges ω γ).card : ℝ) *
            ((C + Real.log (D : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 4) := by
        gcongr
      _ = (C + Real.log (D : ℝ) + 2) * ((defectEdges ω γ).card : ℝ) *
            (Real.log ((n : ℝ) + 2)) ^ 4 := by ring
  · intro k η
    calc
      ((repairFiber ω n v k Φ η).card : ℝ) ≤
          (((D * n ^ 2).choose k * 2 ^ (k * M) : ℕ) : ℝ) := by
        exact_mod_cast hfiber k η
      _ ≤ _ := fine_fiber_absorption C D n M k hD hn1 hM

/-- §4.4→§6: every fixed lattice root eventually lies in B(0,n),
and log(n+2)^4 ≤ log(n+e)^4. No geometric hypothesis is dropped silently. -/
theorem sparse_of_geometric (p : ℝ) (h : Draft.GeometricRepairStatement p) :
    Draft.SparseRepairStatement p := by
  exact sparse_of_geometric_core p h

end Q23.Repair

#print axioms Q23.Repair.geometric_of_fine
#print axioms Q23.Repair.sparse_of_geometric
