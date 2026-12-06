import RepairFiniteSizeData
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
open scoped BigOperators
namespace Q23.RepairPercolation.FiniteSize

/-- Pair every configuration with its unique representative having coordinate `i` false. -/
private lemma bool_sum_pair {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (f : (ι → Bool) → ℝ) :
    (∑ a, f a) = ∑ a, if a i = false then f a + f (Function.update a i true) else 0 := by
  classical
  let s : Finset (ι → Bool) := Finset.univ.filter (fun a => a i = false)
  let t : Finset (ι → Bool) := Finset.univ.filter (fun a => a i ≠ false)
  have hbijection : (∑ a ∈ t, f a) = ∑ a ∈ s, f (Function.update a i true) := by
    refine Finset.sum_bij' (fun a _ => Function.update a i false)
      (fun a _ => Function.update a i true) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp [s]
    · intro a ha
      simp [t]
    · intro a ha
      have hai : a i = true := by
        have h : a i ≠ false := (Finset.mem_filter.mp ha).2
        cases hval : a i <;> simp_all
      simp [Function.update_idem, hai]
    · intro a ha
      have hai : a i = false := (Finset.mem_filter.mp ha).2
      simp [Function.update_idem, hai]
    · intro a ha
      have hai : a i = true := by
        have h : a i ≠ false := (Finset.mem_filter.mp ha).2
        cases hval : a i <;> simp_all
      rw [Function.update_idem, ← hai, Function.update_eq_self]
  calc
    (∑ a, f a) = (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
      simpa [s, t] using (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun a : ι → Bool => a i = false) f).symm
    _ = ∑ a ∈ s, (f a + f (Function.update a i true)) := by rw [hbijection, Finset.sum_add_distrib]
    _ = ∑ a, if a i = false then f a + f (Function.update a i true) else 0 := by
      simp [s, Finset.sum_filter]

private noncomputable def indicator {ι : Type} (A : Set (ι → Bool)) (a : ι → Bool) : ℝ := by
  classical
  exact if a ∈ A then 1 else 0

private lemma derivative_factor {ι : Type} (a : ι → Bool) (i : ι) (p : ℝ) :
    HasDerivAt (fun t : ℝ => if a i = true then t else 1-t)
      (if a i = true then 1 else -1) p := by
  by_cases h : a i = true
  · simpa only [h, if_true] using (hasDerivAt_id' p)
  · simpa [h] using ((hasDerivAt_id' p).const_sub (1:ℝ))

private lemma derivative_slice {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) (p : ℝ) (i : ι) :
    (∑ a : ι → Bool, indicator A a *
      (∏ j ∈ (Finset.univ : Finset ι).erase i, if a j = true then p else 1-p) *
        (if a i = true then (1:ℝ) else -1)) = boolSliceDifference A i p := by
  classical
  let F : (ι → Bool) → ℝ := fun a => indicator A a *
      (∏ j ∈ (Finset.univ : Finset ι).erase i, if a j = true then p else 1-p) *
        (if a i = true then (1:ℝ) else -1)
  rw [show (∑ a : ι → Bool, indicator A a *
      (∏ j ∈ (Finset.univ : Finset ι).erase i, if a j = true then p else 1-p) *
        (if a i = true then (1:ℝ) else -1)) = ∑ a, F a by rfl, bool_sum_pair i F]
  unfold boolSliceDifference
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a i = false
  · have hf : Function.update a i false = a := by
      rw [← ha, Function.update_eq_self]
    have hprod : (∏ j ∈ (Finset.univ : Finset ι).erase i,
        if (Function.update a i true) j = true then p else 1-p) =
        ∏ j ∈ (Finset.univ : Finset ι).erase i, if a j = true then p else 1-p := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [ha, if_true]
    dsimp [F, indicator]
    rw [hf]
    simp only [ha, Bool.false_eq_true, if_false, Function.update_self, if_true, hprod]
    ring
  · simp [ha]

/-- Pure finite sum/product differentiation and pairing of the i=false/true
representatives. No probability monotonicity or critical input. -/
theorem bool_polynomial_hasDerivAt : BoolDerivativeLaw := by
  intro ι _ _ A p
  classical
  have hf (a : ι → Bool) : HasDerivAt
      (fun t : ℝ => indicator A a * ∏ i : ι, if a i = true then t else 1-t)
      (∑ i : ι, indicator A a *
        (∏ j ∈ (Finset.univ : Finset ι).erase i, if a j = true then p else 1-p) *
        (if a i = true then (1:ℝ) else -1)) p := by
    have hp := HasDerivAt.fun_finsetProd
      (u := (Finset.univ : Finset ι)) (fun i _ => derivative_factor a i p)
    have h := hp.const_mul (indicator A a)
    simpa only [Finset.mul_sum, smul_eq_mul, mul_assoc] using h
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (ι → Bool))) (fun a _ => hf a)
  have hfun : (∑ a : ι → Bool, fun t : ℝ =>
      indicator A a * ∏ i : ι, if a i = true then t else 1-t) = boolPolynomial A := by
    funext t
    simp only [Finset.sum_apply, boolPolynomial, indicator]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp_all
  have hderiv : (∑ a : ι → Bool, ∑ i : ι, indicator A a *
      (∏ j ∈ (Finset.univ : Finset ι).erase i, if a j = true then p else 1-p) *
        (if a i = true then (1:ℝ) else -1)) = ∑ i : ι, boolSliceDifference A i p := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact derivative_slice A p i
  rw [hfun, hderiv] at hsum
  exact hsum
end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.bool_polynomial_hasDerivAt
