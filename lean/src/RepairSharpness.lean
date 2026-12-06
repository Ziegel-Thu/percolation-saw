import RepairExploration
import RepairFiniteSize
import RepairSubhalf

namespace Q23.RepairPercolation

/-- The actual finite Russo/differential/limit certificate chain, instantiated
with the independent square-lattice subhalf no-infinite input. No full p_c
identity or literature axiom is assumed. The remaining Harris children stay
explicit upstream until genuinely proved. -/
theorem square_lattice_finite_size_certificate (q : ℝ)
    (hq_lower : 0 ≤ q) (hq_upper : q < 1 / 2) :
    ∃ S : Finset Vertex, (0, 0) ∈ S ∧ finiteSetPhi q S < 1 := by
  exact FiniteSize.certificate_of_subhalf_null square_subhalf_no_infinite q hq_lower hq_upper

/-- Pure block-to-all-scales scalar step. Radius monotonicity and the actual
probability bound suffice; ρ=0 is handled by enlarging to (ρ+1)/2 before logs. -/
theorem exponential_decay_of_block_bound (q ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (L : ℕ) (hL : 1 ≤ L)
    (hblock : ∀ x : Vertex, ∀ k : ℕ,
      percolationMeasure q (OpenConnection x ((k + 1) * L)) ≤ ENNReal.ofReal (ρ ^ k)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : Vertex, ∀ r : ℕ, 1 ≤ r →
      percolationMeasure q (OpenConnection x r) ≤
        ENNReal.ofReal (C * Real.exp (-c * (r : ℝ))) := by
  let a : ℝ := (ρ + 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hρa : ρ ≤ a := by dsimp [a]; linarith
  have halog : Real.log a < 0 := Real.log_neg ha0 ha1
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  let c : ℝ := -Real.log a / (L : ℝ)
  let C : ℝ := Real.exp (-2 * Real.log a)
  have hc : 0 < c := div_pos (neg_pos.mpr halog) hLpos
  refine ⟨C, c, Real.exp_pos _, hc, ?_⟩
  have hmono (x : Vertex) {s t : ℕ} (hst : s ≤ t) :
      OpenConnection x t ⊆ OpenConnection x s := by
    intro ω hω
    rcases hω with ⟨m, γ, hopen, hout⟩
    refine ⟨m, γ, hopen, ?_⟩
    intro hin
    apply hout
    have hstR : (s : ℝ) ≤ t := by exact_mod_cast hst
    exact ⟨hin.1.trans hstR, hin.2.trans hstR⟩
  intro x r _hr
  let k : ℕ := r / L - 1
  have hk : r / L ≤ k + 1 := by dsimp [k]; omega
  have hkL := Nat.mul_le_mul_right L hk
  have hrem := Nat.mod_lt r (show 0 < L by omega)
  have hdiv := Nat.mod_add_div r L
  have hrbound : r ≤ (k + 2) * L := by nlinarith
  have hrR : (r : ℝ) ≤ ((k : ℝ) + 2) * (L : ℝ) := by exact_mod_cast hrbound
  have hrdiv : (r : ℝ) / (L : ℝ) ≤ (k : ℝ) + 2 :=
    (div_le_iff₀ hLpos).2 hrR
  have hexp : (k : ℝ) * Real.log a ≤ -2 * Real.log a - c * (r : ℝ) := by
    have hmul := mul_le_mul_of_nonpos_right hrdiv halog.le
    have heq : (r : ℝ) / (L : ℝ) * Real.log a = -c * (r : ℝ) := by
      dsimp [c]
      ring
    rw [heq] at hmul
    nlinarith [hmul]
  have hexpbound : a ^ k ≤ C * Real.exp (-c * (r : ℝ)) := by
    calc
      a ^ k = Real.exp ((k : ℝ) * Real.log a) := by
        rw [Real.exp_nat_mul, Real.exp_log ha0]
      _ ≤ Real.exp (-2 * Real.log a - c * (r : ℝ)) := Real.exp_le_exp.mpr hexp
      _ = C * Real.exp (-c * (r : ℝ)) := by
        dsimp [C]
        rw [← Real.exp_add]
        congr 1 <;> ring
  have hprob : percolationMeasure q (OpenConnection x r) ≤ ENNReal.ofReal (a ^ k) := by
    by_cases hlarge : L ≤ r
    · have hqpos : 1 ≤ r / L := Nat.div_pos hlarge (by omega)
      have hk_eq : k + 1 = r / L := by dsimp [k]; omega
      have hblockle : (k + 1) * L ≤ r := by
        rw [hk_eq]
        exact Nat.div_mul_le_self r L
      calc
        _ ≤ percolationMeasure q (OpenConnection x ((k + 1) * L)) :=
          MeasureTheory.measure_mono (hmono x hblockle)
        _ ≤ ENNReal.ofReal (ρ ^ k) := hblock x k
        _ ≤ ENNReal.ofReal (a ^ k) := ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ hρ0 hρa k)
    · have hrsmall : r < L := by omega
      have hk0 : k = 0 := by dsimp [k]; rw [Nat.div_eq_of_lt hrsmall]
      simpa [hk0] using (MeasureTheory.prob_le_one :
        percolationMeasure q (OpenConnection x r) ≤ 1)
  exact hprob.trans (ENNReal.ofReal_le_ofReal hexpbound)

/-- Actual subcritical theorem combination, with all genuinely deep statistical
and planar dependencies still explicit as children rather than citation axioms. -/
theorem ordinary_subcritical_decay (q : ℝ) (hq_lower : 0 ≤ q) (hq_upper : q < 1 / 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : Vertex, ∀ r : ℕ, 1 ≤ r →
      percolationMeasure q (OpenConnection x r) ≤
        ENNReal.ofReal (C * Real.exp (-c * (r : ℝ))) := by
  obtain ⟨S, hroot, hphi⟩ := square_lattice_finite_size_certificate q hq_lower hq_upper
  obtain ⟨L, hL, hblock⟩ := finite_set_exploration_bound q hq_lower (by linarith) S hroot hphi
  exact exponential_decay_of_block_bound q (finiteSetPhi q S)
    (finiteSetPhi_nonneg q hq_lower S) hphi L hL hblock

end Q23.RepairPercolation

#print axioms Q23.RepairPercolation.finiteSetPhi_nonneg
#print axioms Q23.RepairPercolation.exponential_decay_of_block_bound
#print axioms Q23.RepairPercolation.ordinary_subcritical_decay
