import RepairDualDecay
import RepairTranslation

/-! Independent supercritical percolation interface A. This module depends only
on the model's translation/duality foundations; it never uses cooling,
connective constants, or a repaired-walk theorem.
Pending geometric/probabilistic dependencies are explicit theorem leaves, NOT
new axioms. The export is a compiled combination, not yet a closed proof. -/
open Filter MeasureTheory
open scoped Topology

namespace Q23
namespace RepairPercolation

/-- Genuine supercritical dependency, retained by the repair middle layer for
further splitting into dual-decay, finite-cluster boundary and union bounds.
No call to the final connective-constant result is permitted. -/
theorem supercritical_box_failure_decay (p : ℝ)
    (hp_lower : 1 / 2 < p) (hp_upper : p < 1) : BoxFailureDecayBound p := by
  exact box_failure_bound_of_dual_decay p (closedDual_subcritical_decay p hp_lower hp_upper)

/-- Pure analytic consequence: the positive polynomial times exponential tail
can be made strictly less than one at a deterministic scale. -/
theorem exists_small_box_failure_of_decay (p : ℝ) (h : BoxFailureDecayBound p) :
    ∃ L : ℕ, percolationMeasure p (NoInfiniteInBox L) < 1 := by
  obtain ⟨C, c, _hC, hc, hbound⟩ := h
  -- Shift the argument to absorb the `(L + 1)^2` factor; `exp c`
  -- compensates for the same shift in the exponential.
  have ht : Tendsto
      (fun n : ℕ => (C * Real.exp c) *
        (((n : ℝ) + 1) ^ 2 * Real.exp (-c * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have ht' := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) c hc).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_apply, Real.rpow_two, mul_zero] using ht'.const_mul (C * Real.exp c)
  have heq (n : ℕ) : (C * Real.exp c) *
      (((n : ℝ) + 1) ^ 2 * Real.exp (-c * ((n : ℝ) + 1))) =
      C * ((n : ℝ) + 1) ^ 2 * Real.exp (-c * (n : ℝ)) := by
    have hexp : c + -c * ((n : ℝ) + 1) = -c * (n : ℝ) := by ring
    rw [← hexp, Real.exp_add]
    ring
  have hevent : ∀ᶠ n : ℕ in atTop,
      C * ((n : ℝ) + 1) ^ 2 * Real.exp (-c * (n : ℝ)) < 1 := by
    filter_upwards [ht.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    rwa [heq] at hn
  obtain ⟨L, hL, hlt⟩ := (eventually_ge_atTop (1 : ℕ) |>.and hevent).exists
  exact ⟨L, (hbound L hL).trans_lt (ENNReal.ofReal_lt_one.mpr hlt)⟩

/-- Translation invariance of the actual independent edge product measure,
including transport of the actual open-cluster reachability predicate. -/
theorem infiniteCluster_measure_translation (p : ℝ) (v : Vertex) :
    percolationMeasure p {ω | inInfiniteCluster ω v} =
      percolationMeasure p {ω | inInfiniteCluster ω (0, 0)} := by
  exact Q23.RepairTranslation.infiniteCluster_measure_translation p v

/-- Countable-zero-set argument; no measurability side-condition and no
conditioning on cluster membership are used. -/
theorem origin_positive_of_small_box_failure (p : ℝ)
    (htranslation : ∀ v : Vertex,
      percolationMeasure p {ω | inInfiniteCluster ω v} =
        percolationMeasure p {ω | inInfiniteCluster ω (0, 0)})
    (hsmall : ∃ L : ℕ, percolationMeasure p (NoInfiniteInBox L) < 1) :
    percolationMeasure p {ω | inInfiniteCluster ω (0, 0)} ≠ 0 := by
  intro hzero
  have hvzero (v : Vertex) : percolationMeasure p {ω | inInfiniteCluster ω v} = 0 := by
    rw [htranslation v, hzero]
  have hglobalzero : percolationMeasure p (⋃ v : Vertex, {ω | inInfiniteCluster ω v}) = 0 :=
    measure_iUnion_null hvzero
  obtain ⟨L, hL⟩ := hsmall
  have hcover : (Set.univ : Set Environment) ⊆
      NoInfiniteInBox L ∪ (⋃ v : Vertex, {ω | inInfiniteCluster ω v}) := by
    intro ω _
    by_cases hω : ω ∈ NoInfiniteInBox L
    · exact Or.inl hω
    · right
      simp only [NoInfiniteInBox, Set.mem_setOf_eq, not_forall, _root_.not_imp, not_not] at hω
      obtain ⟨v, _hv, hInf⟩ := hω
      exact Set.mem_iUnion.mpr ⟨v, hInf⟩
  have hle : (1 : ENNReal) ≤ percolationMeasure p (NoInfiniteInBox L) := by
    calc
      1 = percolationMeasure p Set.univ := (measure_univ).symm
      _ ≤ percolationMeasure p
          (NoInfiniteInBox L ∪ (⋃ v : Vertex, {ω | inInfiniteCluster ω v})) := measure_mono hcover
      _ ≤ percolationMeasure p (NoInfiniteInBox L) +
          percolationMeasure p (⋃ v : Vertex, {ω | inInfiniteCluster ω v}) := measure_union_le _ _
      _ = percolationMeasure p (NoInfiniteInBox L) := by rw [hglobalzero, add_zero]
  exact (not_le_of_gt hL) hle

end RepairPercolation

/-- Shared interface A: positive probability of an infinite cluster at the
origin, under the UNCONDITIONED Bernoulli environment (ENNReal, not `.real`).
The export is frozen; the explicit percolation leaves above are still pending. -/
theorem origin_infiniteCluster_measure_ne_zero (p : ℝ)
    (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    (percolationMeasure p) {ω | inInfiniteCluster ω (0, 0)} ≠ 0 := by
  apply RepairPercolation.origin_positive_of_small_box_failure p
    (RepairPercolation.infiniteCluster_measure_translation p)
  exact RepairPercolation.exists_small_box_failure_of_decay p
    (RepairPercolation.supercritical_box_failure_decay p hp_lower hp_upper)

end Q23

#print axioms Q23.RepairPercolation.exists_small_box_failure_of_decay
#print axioms Q23.RepairPercolation.origin_positive_of_small_box_failure
#print axioms Q23.origin_infiniteCluster_measure_ne_zero
