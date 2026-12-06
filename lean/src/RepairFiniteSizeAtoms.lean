import RepairFiniteSizeData

open MeasureTheory
open scoped BigOperators
namespace Q23.RepairPercolation.FiniteSize

/-- The two atomic masses of the already defined edge law, including endpoints. -/
theorem edge_measure_bool_atom (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (edgeMeasure p).real {b} = if b = true then p else 1 - p := by
  cases b with
  | false =>
    have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    have h := probReal_compl_eq_one_sub (μ := edgeMeasure p) (measurableSet_singleton true)
    rw [hc, edgeMeasure_open ⟨hp0, hp1⟩] at h
    simpa using h
  | true => simpa using edgeMeasure_open ⟨hp0, hp1⟩

/-- A single finite product atom has the product of the actual Bernoulli weights. -/
theorem bool_product_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ι → Bool) :
    (Measure.pi (fun _ : ι => edgeMeasure p)).real {a} =
      ∏ i : ι, (if a i = true then p else 1 - p) := by
  classical
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact edge_measure_bool_atom p hp0 hp1 (a i)

/-- Actual finite product atomic masses and their finite polynomial sum. -/
theorem bool_probability_polynomial : BoolAtomsLaw := by
  intro ι _ _ A p hp0 hp1
  classical
  let s : Finset (ι → Bool) := Finset.univ.filter (fun a => a ∈ A)
  have hs : (s : Set (ι → Bool)) = A := by ext a; simp [s]
  unfold boolProb boolPolynomial
  calc
    (Measure.pi (fun _ : ι => edgeMeasure p)).real A =
        ∑ a ∈ s, (Measure.pi (fun _ : ι => edgeMeasure p)).real {a} := by
      rw [← hs]
      exact (sum_measureReal_singleton s).symm
    _ = ∑ a ∈ s, ∏ i : ι, (if a i = true then p else 1 - p) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact bool_product_atom p hp0 hp1 a
    _ = ∑ a : ι → Bool,
        if a ∈ A then ∏ i : ι, (if a i = true then p else 1 - p) else 0 := by
      simp [s, Finset.sum_filter]

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.edge_measure_bool_atom
#print axioms Q23.RepairPercolation.FiniteSize.bool_product_atom
#print axioms Q23.RepairPercolation.FiniteSize.bool_probability_polynomial
