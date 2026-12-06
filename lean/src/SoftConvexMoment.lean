import SoftConvexGeometry
import SoftConvexHolder
import SoftConvexAssembly
import SoftConvexReindex

open MeasureTheory
namespace Q23
noncomputable section
namespace ConvexMoment

/-- Structural induction step with the lower-dimensional induction hypothesis. -/
theorem option_step_of_branches
    (hbranch : OptionBranchBound) (hassembly : OptionBranchAssembly) : MomentOptionStep := by
  classical
  intro ι fι hsmall
  let canonical : Fintype (Option ι) := inferInstance
  intro foption _ ν _ A
  have hinstances : foption = canonical := Subsingleton.elim _ _
  subst foption
  apply hassembly ι ν A
  intro ha b
  exact hbranch ι ν A ha hsmall b

/-- Empty/equivalence/Option induction, not the final goal as an assumption. -/
theorem moment_of_option_induction
    (hreindex : MomentReindex) (hbase : MomentBase) (hstep : MomentOptionStep) :
    FiniteConvexDistanceMoment := by
  intro ι _ _ ν _ A
  have hall : MomentAt ι :=
    Finite.induction_empty_option (fun e => hreindex e) hbase
      (fun {_} _ h => hstep h) ι
  exact hall ν A

end ConvexMoment

/-- The true finite-product convex-distance exponential moment, composed from
finite-coordinate induction, geometry, Holder, and product integration. -/
theorem finite_convex_distance_moment : FiniteConvexDistanceMoment :=
  ConvexMoment.moment_of_option_induction ConvexMoment.moment_reindex ConvexMoment.moment_base
    (ConvexMoment.option_step_of_branches
      (ConvexMoment.option_branch_bound_of_geometry
        ConvexMoment.option_distance_mix ConvexMoment.option_distance_projection)
      ConvexMoment.option_branch_assembly)

end
end Q23
#print axioms Q23.ConvexMoment.moment_reindex
#print axioms Q23.ConvexMoment.moment_base
#print axioms Q23.ConvexMoment.option_step_of_branches
#print axioms Q23.ConvexMoment.moment_of_option_induction
#print axioms Q23.finite_convex_distance_moment
