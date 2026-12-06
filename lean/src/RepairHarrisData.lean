import RepairDualLaw
import RepairTranslation

open MeasureTheory
namespace Q23.RepairPercolation.Harris

/-- GLOBAL event: some open component is infinite. Unlike the fixed-root event,
this event is unchanged by arbitrary modifications of finitely many edge bits. -/
def AnyInfinite : Set Environment := {ω | ∃ v : Vertex, inInfiniteCluster ω v}

/-- At most one infinite component, with no existence premise. -/
def UniqueInfinite (ω : Environment) : Prop :=
  ∀ v w : Vertex, inInfiniteCluster ω v → inInfiniteCluster ω w → w ∈ openCluster ω v

theorem root_subset_any : {ω : Environment | inInfiniteCluster ω (0, 0)} ⊆ AnyInfinite := by
  intro ω hω
  exact ⟨(0, 0), hω⟩

/-- The ACTUAL complementary crossing-edge law is self-dual at one half. -/
theorem half_dual_preserving :
    MeasurePreserving dualEnvironment (percolationMeasure (1 / 2)) (percolationMeasure (1 / 2)) := by
  refine ⟨dualEnvironmentEquiv.measurable, ?_⟩
  have h := dualEnvironment_map (1 / 2) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.half_dual_preserving
