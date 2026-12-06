import RepairFiniteSizeAtoms
import RepairFiniteSizeAlgebra
import RepairFiniteSizeRusso
import RepairFiniteSizePath
import RepairFiniteSizeCylinder
import RepairFiniteSizeOneArm
import RepairFiniteSizeLimit
import RepairFiniteSizeCut
import RepairFiniteSizeThreshold

open Filter MeasureTheory
open scoped Topology BigOperators
namespace Q23.RepairPercolation.FiniteSize

/-- All finite-Bool children actually instantiated; no cited Russo axiom. -/
theorem finite_bool_russo : BoolRussoLaw :=
  finite_bool_russo_of_children bool_probability_polynomial bool_polynomial_hasDerivAt
    (bool_slice_eq_pivotal_of_atoms bool_probability_polynomial)

theorem finite_bool_pivotal_off_mass : BoolOffMassLaw :=
  bool_pivotal_off_mass_of_atoms bool_probability_polynomial

theorem box_hit_eq_openConnection : BoxHitIdentity :=
  box_hit_eq_openConnection_of_paths restricted_connection_iff_saw first_exit_prefix

/-- Actual infinite product restriction law applied to an arbitrary finite event. -/
theorem finite_event_preimage_probability (hlaw : BoxRestrictLaw)
    (n : ℕ) (p : ℝ) (B : Set (BoxCoord n → Bool)) :
    (percolationMeasure p).real (restrictBox n ⁻¹' B) = boolProb p B := by
  have hm : Measurable (restrictBox n) :=
    measurable_pi_lambda _ (fun e => measurable_pi_apply e.val)
  have hB : MeasurableSet B := (Set.toFinite B).measurableSet
  have h := Measure.map_apply (μ := percolationMeasure p) hm hB
  rw [hlaw n p] at h
  exact (congrArg ENNReal.toReal h).symm

theorem theta_eq_finite_probability
    (hbox : BoxHitIdentity) (hrepr : BoxRepresentationLaw) (hlaw : BoxRestrictLaw)
    (n : ℕ) (p : ℝ) : theta n p = boolProb p (boxFiniteEvent n) := by
  change (percolationMeasure p).real (OpenConnection (0, 0) n) = _
  rw [← hbox n, hrepr n]
  exact finite_event_preimage_probability hlaw n p _

/-- Source event identity and finite pivot identity really enter the derivative
of the ORIGINAL strict-exit probability theta, not a second model's probability. -/
theorem theta_hasDerivAt_of_children
    (hrusso : BoolRussoLaw) (hbox : BoxHitIdentity) (hrepr : BoxRepresentationLaw)
    (hincreasing : BoxIncreasingLaw) (hlaw : BoxRestrictLaw) (hpivot : BoxPivotalLaw)
    (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (theta n)
      (∑ e ∈ boxEdges n, (percolationMeasure p).real (latticePivotal n e)) p := by
  have hd := hrusso (BoxCoord n) (boxFiniteEvent n) (hincreasing n) p hp0 hp1
  have heq : theta n = (fun t : ℝ => boolProb t (boxFiniteEvent n)) :=
    funext (theta_eq_finite_probability hbox hrepr hlaw n)
  rw [← heq] at hd
  have hmass (i : BoxCoord n) : boolProb p (boolPivotal (boxFiniteEvent n) i) =
      (percolationMeasure p).real (latticePivotal n i.val) := by
    rw [hpivot n i]
    exact (finite_event_preimage_probability hlaw n p _).symm
  have hcoeff : (∑ i : BoxCoord n, boolProb p (boolPivotal (boxFiniteEvent n) i)) =
      ∑ e ∈ boxEdges n, (percolationMeasure p).real (latticePivotal n e) := by
    simp_rw [hmass]
    exact Finset.sum_coe_sort (f := fun e : Edge =>
      (percolationMeasure p).real (latticePivotal n e)) (s := boxEdges n)
  rw [hcoeff] at hd
  exact hd

theorem theta_hasDerivAt_russo (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (theta n)
      (∑ e ∈ boxEdges n, (percolationMeasure p).real (latticePivotal n e)) p :=
  theta_hasDerivAt_of_children finite_bool_russo box_hit_eq_openConnection
    box_hit_finite_representation box_finite_event_increasing box_restrict_law
    box_pivotal_finite_representation n p hp0 hp1

/-- q,r endpoints are themselves inside (0,1), so their continuity follows
from the actual derivative theorem; no automatic parameter-continuity claim. -/
theorem theta_continuousOn_closed_interval (n : ℕ) (q r : ℝ)
    (hq0 : 0 < q) (hr1 : r < 1) : ContinuousOn (theta n) (Set.Icc q r) := by
  intro p hp
  exact (theta_hasDerivAt_russo n p (lt_of_lt_of_le hq0 hp.1)
    (lt_of_le_of_lt hp.2 hr1)).continuousAt.continuousWithinAt

/-- Actual event identity/measurability/antitonicity instantiated before limits. -/
theorem one_arm_measure_tendsto_infinite : OneArmMeasureLimit :=
  one_arm_measure_limit_of_events infinite_cluster_eq_iInter_one_arm one_arm_measurable one_arm_antitone

theorem one_arm_real_tendsto_infinite : OneArmRealLimit :=
  one_arm_real_limit_of_measure one_arm_measure_tendsto_infinite

theorem one_arm_uniform_lower_to_infinite : UniformLowerInfinity :=
  one_arm_lower_to_infinite_of_limit one_arm_real_tendsto_infinite

/-- Physical pivot-off mass transported through the SAME canonical finite cube. -/
theorem lattice_off_mass_of_children
    (hoff : BoolOffMassLaw) (hrep : BoxRepresentationLaw)
    (hlaw : BoxRestrictLaw) (hpivot : BoxPivotalLaw) : LatticeOffMassLaw := by
  classical
  intro n p hp0 hp1 e he
  let i : BoxCoord n := ⟨e, he⟩
  have hevt : latticePivotal n e ∩ (boxHit n (0, 0))ᶜ =
      restrictBox n ⁻¹' (boolPivotal (boxFiniteEvent n) i ∩ (boxFiniteEvent n)ᶜ) := by
    change latticePivotal n i.val ∩ (boxHit n (0, 0))ᶜ = _
    rw [hpivot n i, hrep n]
    rfl
  have hmass : boolProb p (boolPivotal (boxFiniteEvent n) i) =
      (percolationMeasure p).real (latticePivotal n e) := by
    change _ = (percolationMeasure p).real (latticePivotal n i.val)
    rw [hpivot n i]
    exact (finite_event_preimage_probability hlaw n p _).symm
  rw [hevt, finite_event_preimage_probability hlaw n p]
  rw [hoff (BoxCoord n) (boxFiniteEvent n) i p hp0 hp1, hmass]

theorem outer_cut_event_supported : OuterCutSupportLaw :=
  outer_cut_event_supported_of_children restrictedConnection_supported_internal
    outer_cut_event_characterization

theorem restricted_outer_cut_factor : RestrictedCutFactorLaw :=
  restricted_outer_cut_factor_of_support restrictedConnection_supported_internal outer_cut_event_supported

theorem outer_cut_partition_inter_mass : CutInterPartitionLaw :=
  outer_cut_partition_inter_mass_of_children outer_cut_subset_inner_box root_in_outer_cut_iff
    outer_cut_event_supported

theorem outer_cut_partition_mass : CutMassLaw :=
  cut_mass_of_children outer_cut_partition_inter_mass box_hit_eq_openConnection box_hit_finite_representation

theorem pivot_one_cut_reindex : PivotOneCutLaw :=
  pivot_one_cut_reindex_of_geometry
    (pivotal_on_outer_cut_of_characterization outer_cut_event_characterization)
    boundary_edge_in_box boundary_orientation_injective

theorem pivot_cut_reindex : PivotCutSumLaw :=
  pivot_cut_reindex_of_children pivot_one_cut_reindex outer_cut_partition_inter_mass
    (lattice_pivotal_measurable_of_representation box_hit_finite_representation)

theorem lattice_pivotal_off_mass : LatticeOffMassLaw :=
  lattice_off_mass_of_children finite_bool_pivotal_off_mass box_hit_finite_representation
    box_restrict_law box_pivotal_finite_representation

theorem weighted_outer_cut_derivative : WeightedCutLaw :=
  weighted_derivative_of_children theta_hasDerivAt_russo lattice_pivotal_off_mass
    pivot_cut_reindex restricted_outer_cut_factor

theorem no_certificate_derivative_inequality : FiniteDifferentialLower :=
  finite_differential_lower_of_cut weighted_outer_cut_derivative outer_cut_partition_mass

theorem finite_radius_lower (q r : ℝ) (hq0 : 0 < q) (hqr : q < r) (hr1 : r < 1)
    (hno : NoCertificateAt q) (n : ℕ) :
    (r - q) / (r * (1 - q)) ≤ theta n r :=
  finite_radius_lower_of_children (finiteSetPhi_mono_of_russo finite_bool_russo)
    integrated_lower_comparison theta_hasDerivAt_russo theta_continuousOn_closed_interval
    no_certificate_derivative_inequality q r hq0 hqr hr1 hno n

theorem no_certificate_positive_infinite (q r : ℝ) (hq0 : 0 < q)
    (hqr : q < r) (hr1 : r < 1) (hno : NoCertificateAt q) :
    ENNReal.ofReal ((r - q) / (r * (1 - q))) ≤
      percolationMeasure r {ω | inInfiniteCluster ω (0, 0)} :=
  no_certificate_positive_infinite_of_children finite_radius_lower
    one_arm_uniform_lower_to_infinite q r hq0 hqr hr1 hno

/-- Full finite-size certificate with ONLY the independent pointwise square-
lattice subhalf input left explicit. It is not an axiom, nor the desired
certificate itself as a premise; repair must prove/instantiate this input. -/
theorem certificate_of_subhalf_null
    (hplanar : ∀ r : ℝ, 0 ≤ r → r < 1 / 2 →
      percolationMeasure r {ω | inInfiniteCluster ω (0, 0)} = 0)
    (q : ℝ) (hq_lower : 0 ≤ q) (hq_upper : q < 1 / 2) :
    ∃ S : Finset Vertex, (0, 0) ∈ S ∧ finiteSetPhi q S < 1 :=
  certificate_of_subhalf_null_of_children finite_radius_lower one_arm_uniform_lower_to_infinite
    hplanar q hq_lower hq_upper

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.theta_hasDerivAt_of_children
#print axioms Q23.RepairPercolation.FiniteSize.theta_hasDerivAt_russo
#print axioms Q23.RepairPercolation.FiniteSize.theta_continuousOn_closed_interval
#print axioms Q23.RepairPercolation.FiniteSize.one_arm_uniform_lower_to_infinite
#print axioms Q23.RepairPercolation.FiniteSize.weighted_outer_cut_derivative
#print axioms Q23.RepairPercolation.FiniteSize.no_certificate_derivative_inequality
#print axioms Q23.RepairPercolation.FiniteSize.finite_bool_russo
#print axioms Q23.RepairPercolation.FiniteSize.finite_radius_lower
#print axioms Q23.RepairPercolation.FiniteSize.no_certificate_positive_infinite
#print axioms Q23.RepairPercolation.FiniteSize.certificate_of_subhalf_null
