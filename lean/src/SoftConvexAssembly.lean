import SoftConvexData

open MeasureTheory
open scoped BigOperators
namespace Q23.ConvexMoment

/-- Fubini over the added Boolean coordinate, with arbitrary biases. -/
theorem option_integral_split {ι : Type} [Fintype ι] [DecidableEq ι]
    (ν : Option ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (Option ι → Bool) → ℝ) :
    (∫ z, f z ∂Measure.pi ν) =
      (ν none).real {false} * (∫ x, f (joinOption false x) ∂Measure.pi (fun i => ν (some i))) +
      (ν none).real {true} * (∫ x, f (joinOption true x) ∂Measure.pi (fun i => ν (some i))) := by
  classical
  let μ := Measure.pi (fun i => ν (some i))
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Bool)).symm
  have he (x : ι → Bool) (b : Bool) : e (x, b) = joinOption b x := by
    funext i
    cases i <;> rfl
  have hmap : (μ.prod (ν none)).map e = Measure.pi ν := by
    exact Measure.pi_map_piOptionEquivProd ν
  rw [← hmap, integral_map_equiv]
  rw [integral_prod_symm _ (Integrable.of_finite)]
  rw [integral_fintype (Integrable.of_finite)]
  simp only [Fintype.sum_bool, smul_eq_mul, he]
  exact add_comm _ _

/-- The two coordinate masses sum to one, including degenerate laws. -/
theorem option_bool_masses (ν : Measure Bool) [IsProbabilityMeasure ν] :
    0 ≤ ν.real {false} ∧ 0 ≤ ν.real {true} ∧ ν.real {false} + ν.real {true} = 1 := by
  refine ⟨measureReal_nonneg, measureReal_nonneg, ?_⟩
  have h := integral_fintype (μ := ν) (f := fun _ : Bool => (1 : ℝ)) (integrable_const 1)
  simp only [integral_const, probReal_univ, one_smul, Fintype.sum_bool, smul_eq_mul, mul_one] at h
  linarith

/-- The mass of a set is the weighted mass of its two sections. -/
theorem option_set_mass {ι : Type} [Fintype ι] [DecidableEq ι]
    (ν : Option ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (A : Set (Option ι → Bool)) :
    (Measure.pi ν).real A =
      (ν none).real {false} * (Measure.pi (fun i => ν (some i))).real (optionSection A false) +
      (ν none).real {true} * (Measure.pi (fun i => ν (some i))).real (optionSection A true) := by
  classical
  have h := option_integral_split ν (A.indicator (fun _ => (1 : ℝ)))
  have hA : MeasurableSet A := Set.toFinite A |>.measurableSet
  have hs (b : Bool) : MeasurableSet (optionSection A b) := Set.toFinite _ |>.measurableSet
  have hf (b : Bool) : (fun x => A.indicator (fun _ => (1 : ℝ)) (joinOption b x)) =
      (optionSection A b).indicator (fun _ => (1 : ℝ)) := by
    funext x
    simp only [Set.indicator, optionSection, Set.mem_setOf_eq]
  rw [hf false, hf true] at h
  simpa only [integral_indicator_const (1 : ℝ) hA,
    integral_indicator_const (1 : ℝ) (hs false),
    integral_indicator_const (1 : ℝ) (hs true), smul_eq_mul, mul_one] using h

/-- Split the Option-coordinate product integral, include the zero-projection-
probability case, and use (E q)(2-E q)≤1. No geometric or induction input. -/
theorem option_branch_assembly : OptionBranchAssembly := by
  classical
  intro ι _ _ ν _ A
  let μ := Measure.pi (fun i => ν (some i))
  let a := μ.real (optionProjection A)
  let a₀ := μ.real (optionSection A false)
  let a₁ := μ.real (optionSection A true)
  let p₀ := (ν none).real {false}
  let p₁ := (ν none).real {true}
  let M := (Measure.pi ν).real A
  let I₀ := branchMoment ν A false
  let I₁ := branchMoment ν A true
  have ha : 0 ≤ a := measureReal_nonneg
  have ha₀ : 0 ≤ a₀ := measureReal_nonneg
  have ha₁ : 0 ≤ a₁ := measureReal_nonneg
  have ⟨hp₀, hp₁, hp⟩ : 0 ≤ p₀ ∧ 0 ≤ p₁ ∧ p₀ + p₁ = 1 := option_bool_masses (ν none)
  have hm : M = p₀*a₀ + p₁*a₁ := option_set_mass ν A
  have hI : (∫ x : Option ι → Bool, Real.exp ((convexDistance x A)^2 / 4)
      ∂(Measure.pi ν)) = p₀*I₀ + p₁*I₁ := by
    exact option_integral_split ν (fun x => Real.exp ((convexDistance x A)^2 / 4))
  dsimp only
  intro hbranch
  change M * (∫ x : Option ι → Bool, Real.exp ((convexDistance x A)^2 / 4)
      ∂(Measure.pi ν)) ≤ 1
  rw [hI]
  rcases ha.eq_or_lt with hzero | hpos
  · have h₀le : a₀ ≤ a := measureReal_mono (Set.subset_union_left)
      (measure_ne_top μ _)
    have h₁le : a₁ ≤ a := measureReal_mono (Set.subset_union_right)
      (measure_ne_top μ _)
    have h₀ : a₀ = 0 := by linarith
    have h₁ : a₁ = 0 := by linarith
    have hM : M = 0 := by rw [hm, h₀, h₁]; ring
    rw [hM, zero_mul]
    norm_num
  · have h₀ : I₀ ≤ (2-a₀/a)/a := hbranch hpos false
    have h₁ : I₁ ≤ (2-a₁/a)/a := hbranch hpos true
    have hweighted : p₀*I₀ + p₁*I₁ ≤ (2 - M/a)/a := by
      have hh := add_le_add (mul_le_mul_of_nonneg_left h₀ hp₀)
        (mul_le_mul_of_nonneg_left h₁ hp₁)
      have heq : p₀*((2-a₀/a)/a) + p₁*((2-a₁/a)/a) = (2-M/a)/a := by
        rw [hm]
        field_simp
        nlinarith
      linarith
    have hM : 0 ≤ M := measureReal_nonneg
    have hstep : M * (p₀*I₀ + p₁*I₁) ≤ M * ((2-M/a)/a) :=
      mul_le_mul_of_nonneg_left hweighted hM
    have heq : M * ((2-M/a)/a) = (M/a) * (2-M/a) := by ring
    rw [heq] at hstep
    nlinarith [sq_nonneg (M/a - 1)]

end Q23.ConvexMoment
#print axioms Q23.ConvexMoment.option_branch_assembly
