import RepairData

open Filter MeasureTheory
namespace Q23.Repair

/-- The logarithmic convention of §6 only enlarges the geometric error. -/
theorem paperLog_pow_le_logScale (n : ℕ) :
    (Real.log ((n : ℝ) + 2)) ^ 4 ≤ (logScale n) ^ 4 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
    exact h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog : Real.log ((n : ℝ) + 2) ≤ logScale n := by
    apply Real.log_le_log (by positivity)
    linarith
  have hnonneg : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  exact pow_le_pow_left₀ hnonneg hlog 4

/-- The full geometric map can be restricted to ANY fixed defect count. -/
theorem lowDefectRepairAt_of_geometric (ω : Environment) (A C : ℝ) (n k : ℕ)
    (v : Vertex) (hC : 0 ≤ C) (h : GeometricRepairAt ω A C n v) :
    LowDefectRepairAt ω v C n k := by
  obtain ⟨Φ, hΦ, hfiber⟩ := h
  have herr : C * (k : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 ≤
      C * (k : ℝ) * (logScale n) ^ 4 :=
    mul_le_mul_of_nonneg_left (paperLog_pow_le_logScale n) (mul_nonneg hC (Nat.cast_nonneg k))
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro γ hγ
    refine ⟨(hΦ γ).1, ?_⟩
    have hlen := (hΦ γ).2.2.1
    rw [hγ] at hlen
    exact hlen.trans herr
  · intro η
    exact (hfiber k η).trans (Real.exp_le_exp.mpr herr)
  · intro hk γ hγ
    exact (hΦ γ).2.2.2 (hγ.trans hk)

/-- Every fixed root eventually lies in the growing common box. -/
theorem eventually_root_in_box (v : Vertex) :
    ∀ᶠ n : ℕ in atTop, v ∈ box (0, 0) (n : ℝ) := by
  filter_upwards [eventually_ge_atTop ⌈max |(v.1 : ℝ)| |(v.2 : ℝ)|⌉₊] with n hn
  have hr : max |(v.1 : ℝ)| |(v.2 : ℝ)| ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  simpa [box] using (max_le_iff.mp hr)

/-- §4.4→§6 with the original all-roots common environment event. -/
theorem sparse_of_geometric_core (p : ℝ) (h : Draft.GeometricRepairStatement p) :
    Draft.SparseRepairStatement p := by
  obtain ⟨A, C, _hA, hC, h⟩ := h
  filter_upwards [h] with ω hω
  intro v hInf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hω, eventually_root_in_box v] with n hn hv
  intro k _hk
  exact lowDefectRepairAt_of_geometric ω A C n k v (by linarith) (hn v hv hInf)

end Q23.Repair

#print axioms Q23.Repair.sparse_of_geometric_core
