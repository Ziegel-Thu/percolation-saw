import Defs
import Mathlib.Combinatorics.SetFamily.FourFunctions

open Set MeasureTheory
open scoped BigOperators

namespace Q23.RepairPercolation.Harris

/-- The actual finite-coordinate marginal of the original edge product. -/
noncomputable def cubeProbability {ι : Type*} [Fintype ι]
    (p : ℝ) (A : Set (ι → Bool)) : ℝ :=
  (Measure.pi (fun _ : ι => edgeMeasure p)).real A

/-- Two decreasing events under the finite Bernoulli product. This is the
finite FKG theorem, to be discharged from Mathlib's weighted FKG inequality. -/
theorem cube_two_lower_fkg {ι : Type*} [Fintype ι] (p : ℝ)
    (A B : Set (ι → Bool)) (hA : IsLowerSet A) (hB : IsLowerSet B) :
    cubeProbability p A * cubeProbability p B ≤ cubeProbability p (A ∩ B) := by
  classical
  let ν : Measure (ι → Bool) := Measure.pi (fun _ : ι => edgeMeasure p)
  let w : (ι → Bool) → ℝ := fun a => ν.real {a}
  let f : (ι → Bool) → ℝ := fun a => if a ∈ A then 1 else 0
  let g : (ι → Bool) → ℝ := fun a => if a ∈ B then 1 else 0
  have hsum (E : Set (ι → Bool)) :
      (∑ a : ι → Bool, w a * (if a ∈ E then 1 else 0)) = cubeProbability p E := by
    let F : Finset (ι → Bool) := Finset.univ.filter (fun a => a ∈ E)
    have hF : (F : Set (ι → Bool)) = E := by ext a; simp [F]
    have h := sum_measureReal_singleton (μ := ν) F
    rw [hF] at h
    simpa [F, Finset.sum_filter, w, cubeProbability, ν, mul_ite] using h
  have htotal : (∑ a : ι → Bool, w a) = 1 := by
    simpa [cubeProbability] using hsum Set.univ
  have hw (a : ι → Bool) : w a = ∏ i : ι, (edgeMeasure p).real {a i} := by
    simp [w, ν, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hmod (a b : ι → Bool) : w a * w b = w (a ⊓ b) * w (a ⊔ b) := by
    rw [hw a, hw b, hw (a ⊓ b), hw (a ⊔ b),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change (edgeMeasure p).real {a i} * (edgeMeasure p).real {b i} =
      (edgeMeasure p).real {(a i) ⊓ (b i)} * (edgeMeasure p).real {(a i) ⊔ (b i)}
    cases ha : a i <;> cases hb : b i <;> simp [mul_comm]
  have hw0 : 0 ≤ w := fun _ => ENNReal.toReal_nonneg
  have hf0 : 0 ≤ f := by intro a; dsimp [f]; split_ifs <;> norm_num
  have hg0 : 0 ≤ g := by intro a; dsimp [g]; split_ifs <;> norm_num
  have hpoint (a b : ι → Bool) :
      (w a * f a) * (w b * g b) ≤ (w (a ⊓ b) * (f (a ⊓ b) * g (a ⊓ b))) * w (a ⊔ b) := by
    by_cases ha : a ∈ A
    · by_cases hb : b ∈ B
      · have hia : a ⊓ b ∈ A := hA inf_le_left ha
        have hib : a ⊓ b ∈ B := hB inf_le_right hb
        simpa [f, g, ha, hb, hia, hib] using le_of_eq (hmod a b)
      · simp only [g, hb, if_false, mul_zero]
        exact mul_nonneg (mul_nonneg (hw0 _) (mul_nonneg (hf0 _) (hg0 _))) (hw0 _)
    · simp only [f, ha, if_false, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (hw0 _) (mul_nonneg (hf0 _) (hg0 _))) (hw0 _)
  have hfg (a : ι → Bool) : f a * g a = if a ∈ A ∩ B then 1 else 0 := by
    by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp [f, g, ha, hb]
  have hfa : (∑ a : ι → Bool, w a * f a) = cubeProbability p A := hsum A
  have hgb : (∑ a : ι → Bool, w a * g a) = cubeProbability p B := hsum B
  have hfgsum : (∑ a : ι → Bool, w a * (f a * g a)) = cubeProbability p (A ∩ B) := by
    convert hsum (A ∩ B) using 1
    apply Finset.sum_congr rfl
    intro a _
    rw [hfg]
    split_ifs <;> rfl
  have h := _root_.four_functions_theorem_univ
    (fun a => w a * f a) (fun a => w a * g a) (fun a => w a * (f a * g a)) w
    (fun a => mul_nonneg (hw0 a) (hf0 a)) (fun a => mul_nonneg (hw0 a) (hg0 a))
    (fun a => mul_nonneg (hw0 a) (mul_nonneg (hf0 a) (hg0 a))) hw0 hpoint
  rw [hfa, hgb, hfgsum, htotal, mul_one] at h
  exact h

/-- Finite iteration of the two-event inequality; no new correlation input. -/
theorem cube_lower_family_fkg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ) (A : κ → Set (ι → Bool)) (hA : ∀ s, IsLowerSet (A s)) :
    (∏ s : κ, cubeProbability p (A s)) ≤ cubeProbability p (⋂ s : κ, A s) := by
  classical
  have h (J : Finset κ) :
      (∏ s ∈ J, cubeProbability p (A s)) ≤ cubeProbability p (⋂ s ∈ J, A s) := by
    induction J using Finset.induction_on with
    | empty => simp [cubeProbability]
    | @insert s J hs ih =>
      have hinter : (⋂ j ∈ insert s J, A j) = A s ∩ (⋂ j ∈ J, A j) := by
        ext a
        simp
      rw [Finset.prod_insert hs, hinter]
      have hlower : IsLowerSet (⋂ j ∈ J, A j) :=
        isLowerSet_iInter (fun j => isLowerSet_iInter (fun _ => hA j))
      exact (mul_le_mul_of_nonneg_left ih ENNReal.toReal_nonneg).trans
        (cube_two_lower_fkg p (A s) (⋂ j ∈ J, A j) (hA s) hlower)
  simpa using h Finset.univ

/-- The finite law is a proved marginal of the given infinite product. -/
theorem finite_restriction_probability (p : ℝ) (I : Finset Edge)
    (A : Set (I → Bool)) :
    (percolationMeasure p).real (I.restrict ⁻¹' A) = cubeProbability p A := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hm : (percolationMeasure p).map I.restrict =
      Measure.pi (fun _ : I => edgeMeasure p) :=
    Measure.infinitePi_map_restrict (μ := fun _ : Edge => edgeMeasure p)
  have hr : Measurable (I.restrict : Environment → I → Bool) := by
    exact measurable_pi_iff.mpr (fun e => measurable_pi_apply e.val)
  rw [cubeProbability, measureReal_def, measureReal_def, ← hm]
  exact congrArg ENNReal.toReal (Measure.map_apply hr hA).symm

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.cube_two_lower_fkg
#print axioms Q23.RepairPercolation.Harris.cube_lower_family_fkg
#print axioms Q23.RepairPercolation.Harris.finite_restriction_probability
