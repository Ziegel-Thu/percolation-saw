import SoftConvexData

open MeasureTheory
namespace Q23.ConvexMoment
noncomputable section

/-- Reindexing preserves the actual convex-hull Euclidean distance. -/
theorem convexDistance_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → Bool) (A : Set (ι → Bool)) :
    convexDistance (fun j => x (e.symm j))
      ((fun z : ι → Bool => fun j => z (e.symm j)) '' A) = convexDistance x A := by
  classical
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hcoords (z : ι → Bool) :
      T (softClosedCoords z) = softClosedCoords (fun j => z (e.symm j)) := by
    ext j
    simp [T, softClosedCoords, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft']
  have himage : T '' (softClosedCoords '' A) =
      softClosedCoords '' ((fun z : ι → Bool => fun j => z (e.symm j)) '' A) := by
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, hcoords z⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hp⟩
      exact ⟨softClosedCoords z, ⟨z, hz, rfl⟩, (hcoords z).trans hp⟩
  have hhull : T '' convexHull ℝ (softClosedCoords '' A) =
      convexHull ℝ (T '' (softClosedCoords '' A)) := by
    exact T.toLinearEquiv.toLinearMap.image_convexHull _
  unfold convexDistance
  rw [← hcoords x, ← himage, ← hhull, Metric.infDist_image T.isometry]

/-- Reindex the actual Euclidean coordinates, Boolean vertices, and product law. -/
theorem moment_reindex : MomentReindex := by
  classical
  intro ι κ e h _ _ ν _ A
  letI : Fintype ι := Fintype.ofEquiv κ e.symm
  letI : DecidableEq ι := Classical.decEq ι
  let E : (ι → Bool) ≃ᵐ (κ → Bool) := MeasurableEquiv.piCongrLeft (fun _ : κ => Bool) e
  let μ : ι → Measure Bool := fun i => ν (e i)
  have hp : MeasurePreserving E (Measure.pi μ) (Measure.pi ν) :=
    measurePreserving_piCongrLeft ν e
  have hfun (x : ι → Bool) (j : κ) : E x j = x (e.symm j) := by
    obtain ⟨i, rfl⟩ := e.surjective j
    simpa [E] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => Bool) e x i)
  have hset : (fun x : ι → Bool => E x) '' (E ⁻¹' A) = A :=
    Set.image_preimage_eq A E.surjective
  have hdist (x : ι → Bool) : convexDistance (E x) A = convexDistance x (E ⁻¹' A) := by
    have h := convexDistance_reindex e x (E ⁻¹' A)
    simpa only [← hfun, hset] using h
  have hmeasure : (Measure.pi μ).real (E ⁻¹' A) = (Measure.pi ν).real A := by
    have h := Measure.map_apply (μ := Measure.pi μ) E.measurable (Set.toFinite A).measurableSet
    rw [hp.map_eq] at h
    exact congrArg ENNReal.toReal h.symm
  have hint :
      (∫ x : ι → Bool, Real.exp ((convexDistance x (E ⁻¹' A))^2 / 4) ∂(Measure.pi μ)) =
      (∫ y : κ → Bool, Real.exp ((convexDistance y A)^2 / 4) ∂(Measure.pi ν)) := by
    rw [← hp.integral_comp' (fun y => Real.exp ((convexDistance y A)^2 / 4))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by dsimp only; rw [hdist])
  have hmoment := h μ (E ⁻¹' A)
  rw [hmeasure, hint] at hmoment
  exact hmoment

/-- Dimension-zero initial case, including the empty set. -/
theorem moment_base : MomentBase := by
  classical
  intro _ _ ν _ A
  have hdist (x : PEmpty → Bool) : convexDistance x A = 0 := by
    by_cases hA : A.Nonempty
    · obtain ⟨y, hy⟩ := hA
      have hxy : x = y := Subsingleton.elim _ _
      subst y
      apply Metric.infDist_zero_of_mem
      exact subset_convexHull ℝ _ ⟨x, hy, rfl⟩
    · have hempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
      simp [convexDistance, hempty, Metric.infDist_empty]
  have hprob : (Measure.pi ν).real A ≤ 1 := measureReal_le_one
  simpa only [hdist, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, Real.exp_zero,
    integral_const, smul_eq_mul, probReal_univ, measure_univ, ENNReal.toReal_one, one_mul, mul_one] using hprob

end
end Q23.ConvexMoment
#print axioms Q23.ConvexMoment.convexDistance_reindex
#print axioms Q23.ConvexMoment.moment_reindex
#print axioms Q23.ConvexMoment.moment_base
