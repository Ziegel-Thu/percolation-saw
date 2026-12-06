import RepairFiniteSizeData

open Filter MeasureTheory
open scoped Topology
namespace Q23.RepairPercolation.FiniteSize

/-- Existing continuity from above, only after ACTUAL event identity,
measurability, antitonicity and finite probability have been supplied. -/
theorem one_arm_measure_limit_of_events
    (hid : OneArmEventIdentity) (hmeas : OneArmMeasurability)
    (hanti : OneArmAntitonicity) : OneArmMeasureLimit := by
  intro p
  have h := tendsto_measure_iInter_atTop
    (μ := percolationMeasure p) (fun n => (hmeas n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [← hid] at h
  exact h

/-- toReal is continuous at the finite probability limit, not at ENNReal.top.
This is n-continuity at FIXED p, not continuity of an infinite law in p. -/
theorem one_arm_real_limit_of_measure (hlimit : OneArmMeasureLimit) : OneArmRealLimit := by
  intro p
  have h := (ENNReal.continuousAt_toReal (measure_ne_top (percolationMeasure p)
    {ω | inInfiniteCluster ω (0, 0)})).tendsto.comp (hlimit p)
  exact h

theorem one_arm_lower_to_infinite_of_limit (hlimit : OneArmRealLimit) : UniformLowerInfinity := by
  intro p c hbound
  exact ge_of_tendsto (hlimit p) (Eventually.of_forall hbound)

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.one_arm_measure_limit_of_events
#print axioms Q23.RepairPercolation.FiniteSize.one_arm_real_limit_of_measure
#print axioms Q23.RepairPercolation.FiniteSize.one_arm_lower_to_infinite_of_limit
