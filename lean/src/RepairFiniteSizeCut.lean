import RepairFiniteSizeCutPath
import RepairFiniteSizeCutPivotal
import RepairFiniteSizeCutSupport
import RepairFiniteSizeCutReindex

open MeasureTheory
open scoped BigOperators
namespace Q23.RepairPercolation.FiniteSize

/-- New-cut finite partition + actual box identity give 1-theta, with actual
measurability and finite probability supplied rather than silently assumed. -/
theorem cut_mass_of_children
    (hpartition : CutInterPartitionLaw) (hbox : BoxHitIdentity) (hrep : BoxRepresentationLaw) :
    CutMassLaw := by
  intro n p
  have hr : Measurable (restrictBox n) :=
    measurable_pi_lambda _ (fun e => measurable_pi_apply e.val)
  have hhit : MeasurableSet (boxHit n (0, 0)) := by
    rw [hrep n]
    exact hr (Set.toFinite (boxFiniteEvent n)).measurableSet
  have hpart := hpartition n p Set.univ MeasurableSet.univ
  simp only [Set.univ_inter] at hpart
  rw [hpart, probReal_compl_eq_one_sub (μ := percolationMeasure p) hhit, hbox n]
  rfl

/-- Actual DCT (2.12) assembly from smaller proven-in-their-own-right identities.
No parameter is the desired weighted identity itself; no division by p or 1-p. -/
theorem weighted_derivative_of_children
    (hrusso : ThetaRussoLaw) (hoff : LatticeOffMassLaw)
    (hreindex : PivotCutSumLaw) (hfactor : RestrictedCutFactorLaw) : WeightedCutLaw := by
  classical
  intro n p hp0 hp1
  have hd := (hrusso n p hp0 hp1).deriv
  have ho : (∑ e ∈ boxEdges n,
      (percolationMeasure p).real (latticePivotal n e ∩ (boxHit n (0, 0))ᶜ)) =
      (1 - p) * ∑ e ∈ boxEdges n, (percolationMeasure p).real (latticePivotal n e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    exact hoff n p hp0.le hp1.le e he
  have hcut (S : Finset Vertex) (hS : S ∈ admissibleCuts n) :
      (∑ xy ∈ finiteSetBoundary S,
        (percolationMeasure p).real (RestrictedConnection S (0, 0) xy.1 ∩ outerCutEvent n S)) =
      (∑ xy ∈ finiteSetBoundary S,
        (percolationMeasure p).real (RestrictedConnection S (0, 0) xy.1)) *
          (percolationMeasure p).real (outerCutEvent n S) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro xy _
    exact hfactor n S xy.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) p
  calc
    p * (1 - p) * deriv (theta n) p =
        p * (∑ e ∈ boxEdges n,
          (percolationMeasure p).real (latticePivotal n e ∩ (boxHit n (0, 0))ᶜ)) := by
      rw [ho, hd]
      ring
    _ = p * (∑ S ∈ admissibleCuts n, ∑ xy ∈ finiteSetBoundary S,
        (percolationMeasure p).real (RestrictedConnection S (0, 0) xy.1 ∩ outerCutEvent n S)) := by
      rw [hreindex n p]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [hcut S hS]
      unfold finiteSetPhi
      ring

/-- Actual upper finite-differential combination; no infimum API or critical
value is assumed. All finite origin sets have phi>=1 under the negated certificate. -/
theorem finite_differential_lower_of_cut
    (hweighted : WeightedCutLaw) (hmass : CutMassLaw) : FiniteDifferentialLower := by
  classical
  intro p n hp0 hp1 hno
  calc
    1 - theta n p = ∑ S ∈ admissibleCuts n,
        (percolationMeasure p).real (outerCutEvent n S) := (hmass n p).symm
    _ ≤ ∑ S ∈ admissibleCuts n,
        finiteSetPhi p S * (percolationMeasure p).real (outerCutEvent n S) := by
      apply Finset.sum_le_sum
      intro S hS
      have hroot : (0, 0) ∈ S := (Finset.mem_filter.mp hS).2
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hno S hroot)
        (measureReal_nonneg : 0 ≤ (percolationMeasure p).real (outerCutEvent n S))
    _ = p * (1 - p) * deriv (theta n) p := (hweighted n p hp0 hp1).symm

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.cut_mass_of_children
#print axioms Q23.RepairPercolation.FiniteSize.weighted_derivative_of_children
#print axioms Q23.RepairPercolation.FiniteSize.finite_differential_lower_of_cut
