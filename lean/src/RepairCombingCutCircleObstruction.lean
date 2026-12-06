import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Function unitInterval
open scoped Topology

namespace Q23.Repair

/-- Real-angle path lifting forbids a continuous global real angle on the
unit circle. This is the obstruction for preserving the marked Jordan side. -/
theorem circle_no_continuous_angle (F : C(Circle,ℝ)) :
    ¬ ∀ x, Circle.exp (F x) = x := by
  intro h
  let θ (t : I) : ℝ := (2 * Real.pi) * t.val
  have hθ : Continuous θ := continuous_const.mul continuous_subtype_val
  have eq : (fun t : I => F (Circle.exp (θ t))) = fun t : I => F 1 + θ t := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq
      (F.continuous.comp (Circle.exp.continuous.comp hθ)) (continuous_const.add hθ) ?_ (0:I) ?_
    · funext t
      change Circle.exp (F (Circle.exp (θ t))) = Circle.exp (F 1 + θ t)
      rw [h, Circle.exp_add, h, one_mul]
    · simp [θ,Circle.exp_zero]
  have e := congrFun eq (1:I)
  have h1 : θ (1:I) = 2 * Real.pi := by simp [θ]
  rw [h1,Circle.exp_two_pi] at e
  linarith [Real.pi_pos]

/-- The identity of the unit circle is not freely homotopic to a constant.
No choice of basepoint or winding-number normalization is needed. -/
theorem circle_no_constant_to_identity (H : C(I × Circle,Circle)) (c : Circle)
    (h0 : ∀ x, H (0,x) = c) (h1 : ∀ x, H (1,x) = x) : False := by
  obtain ⟨a,ha⟩ := Circle.exp_surjective c
  let init := ContinuousMap.const Circle a
  have hi (x : Circle) : H (0,x) = Circle.exp (init x) := (h0 x).trans ha.symm
  let L := Circle.isCoveringMap_exp.liftHomotopy H init hi
  let S : C(Circle,ℝ) := ⟨fun x => L (1,x),L.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  apply circle_no_continuous_angle S
  intro x
  exact (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H init hi) (1,x)).trans (h1 x)
end Q23.Repair
#print axioms Q23.Repair.circle_no_constant_to_identity
