import RepairFiniteSizeData
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import RepairFiniteSizeCylinder
import RepairExplorationPath

open MeasureTheory
open scoped Topology BigOperators

namespace Q23.RepairPercolation.FiniteSize

/-- The genuine S-restricted connection is monotone in the parameter. Its
finite representation uses only the already-defined canonical box cube. -/
private theorem restricted_probability_mono_of_russo (hrusso : BoolRussoLaw)
    (q r : ℝ) (hq0 : 0 < q) (hqr : q ≤ r) (hr1 : r < 1)
    (S : Finset Vertex) (x y : Vertex) :
    (percolationMeasure q).real (RestrictedConnection S x y) ≤
      (percolationMeasure r).real (RestrictedConnection S x y) := by
  classical
  obtain ⟨N, hN⟩ := Exploration.scale_exists S
  have hS : S ⊆ outerBox N := by
    intro v hv
    apply (mem_originBoxVertices (N + 1) v).2
    have hvbox := hN.2.1 v hv
    have hradius : (((N - 1 : ℕ) : ℝ)) ≤ (((N + 1 : ℕ) : ℝ)) := by
      exact_mod_cast (show N - 1 ≤ N + 1 by omega)
    exact ⟨hvbox.1.trans hradius, hvbox.2.trans hradius⟩
  have hinside : innerEdges (S : Set Vertex) ⊆ innerEdges (outerBox N : Set Vertex) := by
    intro e he v hv
    exact hS (he v hv)
  -- The finite event is local to this argument and uses the canonical extension.
  let A : Set (BoxCoord N → Bool) := {a | extendBox N a ∈ RestrictedConnection S x y}
  have hrepr : RestrictedConnection S x y = restrictBox N ⁻¹' A := by
    ext ω
    change ω ∈ RestrictedConnection S x y ↔
      extendBox N (restrictBox N ω) ∈ RestrictedConnection S x y
    apply restrictedConnection_congr_internal S x y ω (extendBox N (restrictBox N ω))
    intro e he
    exact (extend_restrictBox_agree N ω e (hinside he)).symm
  have hA : BoolIncreasing A := by
    intro a b hab ha
    change extendBox N b ∈ RestrictedConnection S x y
    apply restrictedConnection_mono_internal S x y (extendBox N a) (extendBox N b) _ ha
    intro e he ho
    have he' : e ∈ boxEdges N := (mem_boxEdges_iff N e).2 (hinside he)
    simp only [extendBox, dif_pos he'] at ho ⊢
    exact hab ⟨e, he'⟩ ho
  have hprob (p : ℝ) : (percolationMeasure p).real (RestrictedConnection S x y) =
      boolProb p A := by
    rw [hrepr]
    have hm : Measurable (restrictBox N) :=
      measurable_pi_lambda _ (fun e => measurable_pi_apply e.val)
    have hmeas : MeasurableSet A := (Set.toFinite A).measurableSet
    have h := Measure.map_apply (μ := percolationMeasure p) hm hmeas
    rw [box_restrict_law N p] at h
    exact (congrArg ENNReal.toReal h).symm
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc q r) :
      HasDerivAt (fun u : ℝ => boolProb u A)
        (∑ i : BoxCoord N, boolProb t (boolPivotal A i)) t :=
    hrusso (BoxCoord N) A hA t (lt_of_lt_of_le hq0 ht.1) (lt_of_le_of_lt ht.2 hr1)
  have hmono : MonotoneOn (fun t : ℝ => boolProb t A) (Set.Icc q r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q r)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  rw [hprob q, hprob r]
  exact hmono ⟨le_rfl, hqr⟩ ⟨hqr, le_rfl⟩ hqr

/-- Real phi monotonicity in the interior parameter interval. Encode any finite
S-restricted connection in a sufficiently large CANONICAL box cube; use the
already-established finite Russo law for nonnegative pivot derivative (or an
existing finite Holley application), rather than creating another coupling law.
The explicit Russo parameter permits independent development and avoids a cycle. -/
theorem finiteSetPhi_mono_of_russo (hrusso : BoolRussoLaw)
    (q r : ℝ) (hq0 : 0 < q) (hqr : q ≤ r) (hr1 : r < 1) (S : Finset Vertex) :
    finiteSetPhi q S ≤ finiteSetPhi r S := by
  unfold finiteSetPhi
  have hsum :
      (∑ xy ∈ finiteSetBoundary S,
        (percolationMeasure q).real (RestrictedConnection S (0, 0) xy.1)) ≤
      ∑ xy ∈ finiteSetBoundary S,
        (percolationMeasure r).real (RestrictedConnection S (0, 0) xy.1) := by
    apply Finset.sum_le_sum
    intro xy hxy
    exact restricted_probability_mono_of_russo hrusso q r hq0 hqr hr1 S (0, 0) xy.1
  have hnonneg : 0 ≤ ∑ xy ∈ finiteSetBoundary S,
      (percolationMeasure q).real (RestrictedConnection S (0, 0) xy.1) :=
    Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  exact mul_le_mul hqr hsum hnonneg (le_of_lt (lt_of_lt_of_le hq0 hqr))

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.finiteSetPhi_mono_of_russo
