import RepairFiniteSizeAtoms
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import RepairFiniteSizeAlgebra
import RepairFiniteSizeRusso
import RepairFiniteSizePath
import RepairFiniteSizeCylinder
import RepairFiniteSizeOneArm
import RepairFiniteSizeLimit

/-! Only independent finite-probability/path/measure ancestors are imported.
No FiniteSize entry/certificate, Sharpness parent, A, ordinary decay, Subhalf
root, or half-no-infinite theorem is imported or invoked. -/
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Q23.RepairPercolation
namespace SubhalfMonotonicity
open FiniteSize

private theorem finite_russo : BoolRussoLaw :=
  finite_bool_russo_of_children bool_probability_polynomial bool_polynomial_hasDerivAt
    (bool_slice_eq_pivotal_of_atoms bool_probability_polynomial)

/-- A consumer composition of the already-proved canonical finite box laws. -/
private theorem theta_finite (n : ℕ) (p : ℝ) :
    theta n p = boolProb p (boxFiniteEvent n) := by
  have hbox : BoxHitIdentity :=
    box_hit_eq_openConnection_of_paths restricted_connection_iff_saw first_exit_prefix
  have hr : Measurable (restrictBox n) :=
    measurable_pi_lambda _ (fun e => measurable_pi_apply e.val)
  have hB : MeasurableSet (boxFiniteEvent n) := (Set.toFinite _).measurableSet
  have h := Measure.map_apply (μ := percolationMeasure p) hr hB
  rw [box_restrict_law n p] at h
  change (percolationMeasure p).real (OpenConnection (0, 0) n) = _
  rw [← hbox n, box_hit_finite_representation n]
  exact (congrArg ENNReal.toReal h).symm

private theorem polynomial_continuous {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) : Continuous (boolPolynomial A) := by
  classical
  unfold boolPolynomial
  apply continuous_finset_sum
  intro a _
  by_cases ha : a ∈ A
  · simp only [if_pos ha]
    apply continuous_finset_prod
    intro i _
    by_cases hi : a i = true
    · simp only [if_pos hi]
      exact continuous_id
    · simp only [if_neg hi]
      exact continuous_const.sub continuous_id
  · simp only [if_neg ha]
    exact continuous_const

/-- Closed-unit endpoint continuity, not a derivative claim for clamp at 0 or 1. -/
private theorem theta_continuous_unit (n : ℕ) : ContinuousOn (theta n) (Set.Icc 0 1) := by
  have hp : ContinuousOn (boolPolynomial (boxFiniteEvent n)) (Set.Icc 0 1) :=
    (polynomial_continuous (boxFiniteEvent n)).continuousOn
  have heq : Set.EqOn (theta n) (boolPolynomial (boxFiniteEvent n)) (Set.Icc 0 1) := by
    intro p hunit
    rw [theta_finite n p]
    exact bool_probability_polynomial (BoxCoord n) (boxFiniteEvent n) p hunit.1 hunit.2
  exact hp.congr heq

private theorem theta_mono_unit (n : ℕ) : MonotoneOn (theta n) (Set.Icc 0 1) := by
  let A := boxFiniteEvent n
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (theta_continuous_unit n)
    (f' := fun p => ∑ i : BoxCoord n, boolProb p (boolPivotal A i))
  · intro p hp
    rw [interior_Icc] at hp
    have hd := finite_russo (BoxCoord n) A (box_finite_event_increasing n) p hp.1 hp.2
    have heq : theta n = (fun t : ℝ => boolProb t A) := funext (theta_finite n)
    rw [← heq] at hd
    exact hd.hasDerivWithinAt
  · intro p hp
    exact Finset.sum_nonneg (fun _ _ => measureReal_nonneg)

private theorem real_limit : OneArmRealLimit :=
  one_arm_real_limit_of_measure
    (one_arm_measure_limit_of_events infinite_cluster_eq_iInter_one_arm one_arm_measurable one_arm_antitone)

end SubhalfMonotonicity

/-- Actual infinite-cluster event monotonicity, from finite-radius comparison
including endpoints and genuine fixed-parameter probability limits. No planar,
certificate, critical-value, conditioned-law, or infinite-event continuity input. -/
theorem infinite_cluster_measure_mono (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (percolationMeasure p) {ω | inInfiniteCluster ω (0, 0)} ≤
      (percolationMeasure q) {ω | inInfiniteCluster ω (0, 0)} := by
  have hθ (n : ℕ) : FiniteSize.theta n p ≤ FiniteSize.theta n q :=
    SubhalfMonotonicity.theta_mono_unit n ⟨hp, hpq.trans hq⟩ ⟨hp.trans hpq, hq⟩ hpq
  have hreal := le_of_tendsto_of_tendsto (SubhalfMonotonicity.real_limit p)
    (SubhalfMonotonicity.real_limit q) (Eventually.of_forall hθ)
  calc
    _ = ENNReal.ofReal ((percolationMeasure p).real {ω | inInfiniteCluster ω (0, 0)}) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((percolationMeasure q).real {ω | inInfiniteCluster ω (0, 0)}) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := ofReal_measureReal (measure_ne_top _ _)

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.infinite_cluster_measure_mono
