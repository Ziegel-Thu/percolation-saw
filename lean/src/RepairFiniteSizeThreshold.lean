import RepairFiniteSizeData
import RepairFiniteSizeComparison
import RepairFiniteSizePhi
import RepairFiniteSizeLimit

open Filter MeasureTheory
open scoped Topology
namespace Q23.RepairPercolation.FiniteSize

/-- Pure interval assembly. All p in [q,r] have no finite phi certificate by
monotonicity; actual theta regularity handles BOTH closed-interval endpoints. -/
theorem finite_radius_lower_of_children
    (hmono : ∀ (q r : ℝ), 0 < q → q ≤ r → r < 1 → ∀ S : Finset Vertex,
      finiteSetPhi q S ≤ finiteSetPhi r S)
    (hcompare : ∀ (q r : ℝ), 0 < q → q < r → r < 1 → ∀ (f df : ℝ → ℝ),
      0 ≤ f q → ContinuousOn f (Set.Icc q r) →
      (∀ p ∈ Set.Ioo q r, HasDerivAt f (df p) p) →
      (∀ p ∈ Set.Ioo q r, 1 - f p ≤ p * (1 - p) * df p) →
      (r - q) / (r * (1 - q)) ≤ f r)
    (hrusso : ThetaRussoLaw)
    (hcontinuous : ∀ (n : ℕ) (q r : ℝ), 0 < q → r < 1 →
      ContinuousOn (theta n) (Set.Icc q r))
    (hdifferential : FiniteDifferentialLower)
    (q r : ℝ) (hq0 : 0 < q) (hqr : q < r) (hr1 : r < 1)
    (hno : NoCertificateAt q) (n : ℕ) :
    (r - q) / (r * (1 - q)) ≤ theta n r := by
  have hpropagate (p : ℝ) (hqp : q ≤ p) (hpr : p ≤ r) : NoCertificateAt p := by
    intro S hroot
    exact (hno S hroot).trans (hmono q p hq0 hqp (lt_of_le_of_lt hpr hr1) S)
  apply hcompare q r hq0 hqr hr1 (theta n) (deriv (theta n))
    (measureReal_nonneg : 0 ≤ theta n q) (hcontinuous n q r hq0 hr1)
  · intro p hp
    have hd := hrusso n p (lt_trans hq0 hp.1) (lt_trans hp.2 hr1)
    exact hd.congr_deriv hd.deriv.symm
  · intro p hp
    exact hdifferential p n (lt_trans hq0 hp.1) (lt_trans hp.2 hr1)
      (hpropagate p hp.1.le hp.2.le)

/-- The actual event/measure limit, not a presumed infinite-volume theorem. -/
theorem no_certificate_positive_infinite_of_children
    (hfinite : ∀ (q r : ℝ), 0 < q → q < r → r < 1 → NoCertificateAt q → ∀ n : ℕ,
      (r - q) / (r * (1 - q)) ≤ theta n r)
    (hlimit : UniformLowerInfinity)
    (q r : ℝ) (hq0 : 0 < q) (hqr : q < r) (hr1 : r < 1) (hno : NoCertificateAt q) :
    ENNReal.ofReal ((r - q) / (r * (1 - q))) ≤
      percolationMeasure r {ω | inInfiniteCluster ω (0, 0)} := by
  have h := hlimit r ((r - q) / (r * (1 - q))) (hfinite q r hq0 hqr hr1 hno)
  calc
    _ ≤ ENNReal.ofReal ((percolationMeasure r).real {ω | inInfiniteCluster ω (0, 0)}) :=
      ENNReal.ofReal_le_ofReal h
    _ = _ := ofReal_measureReal (measure_ne_top _ _)

/-- Original certificate conclusion from smaller finite-volume/limit children
and a SEPARATE pointwise Harris/Zhang input. No pc identity is assumed; the
planar input is not an axiom here and must be proved independently by repair. -/
theorem certificate_of_subhalf_null_of_children
    (hfinite : ∀ (q r : ℝ), 0 < q → q < r → r < 1 → NoCertificateAt q → ∀ n : ℕ,
      (r - q) / (r * (1 - q)) ≤ theta n r)
    (hlimit : UniformLowerInfinity)
    (hplanar : ∀ r : ℝ, 0 ≤ r → r < 1 / 2 →
      percolationMeasure r {ω | inInfiniteCluster ω (0, 0)} = 0)
    (q : ℝ) (hq_lower : 0 ≤ q) (hq_upper : q < 1 / 2) :
    ∃ S : Finset Vertex, (0, 0) ∈ S ∧ finiteSetPhi q S < 1 := by
  by_cases hqzero : q = 0
  · subst q
    refine ⟨{(0, 0)}, by simp, ?_⟩
    simp [finiteSetPhi]
  · have hqpos : 0 < q := lt_of_le_of_ne hq_lower (Ne.symm hqzero)
    by_contra hcert
    have hno : NoCertificateAt q := by
      intro S hroot
      exact le_of_not_gt (fun hphi => hcert ⟨S, hroot, hphi⟩)
    let r : ℝ := (q + 1 / 2) / 2
    have hqr : q < r := by dsimp [r]; linarith
    have hr0 : 0 < r := hqpos.trans hqr
    have hrhalf : r < 1 / 2 := by dsimp [r]; linarith
    have hr1 : r < 1 := by linarith
    have hc : 0 < (r - q) / (r * (1 - q)) :=
      div_pos (sub_pos.mpr hqr) (mul_pos hr0 (by linarith))
    have hbound := no_certificate_positive_infinite_of_children hfinite hlimit q r hqpos hqr hr1 hno
    rw [hplanar r hr0.le hrhalf] at hbound
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hc)) hbound

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.finite_radius_lower_of_children
#print axioms Q23.RepairPercolation.FiniteSize.no_certificate_positive_infinite_of_children
#print axioms Q23.RepairPercolation.FiniteSize.certificate_of_subhalf_null_of_children
