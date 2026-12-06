import RepairHarrisTailData
import RepairFiniteSizeOneArm

open MeasureTheory
namespace Q23.RepairPercolation.Harris.Tail

/-- Consumer of the true root one-arm event identity, existing measurable
translation, and countable union over Vertex. Environment is NOT countable. -/
theorem any_infinite_measurable : MeasurableSet AnyInfinite := by
  have hzero : MeasurableSet {ω : Environment | inInfiniteCluster ω (0, 0)} := by
    rw [FiniteSize.infinite_cluster_eq_iInter_one_arm]
    exact MeasurableSet.iInter FiniteSize.one_arm_measurable
  have hroot (v : Vertex) : MeasurableSet {ω : Environment | inInfiniteCluster ω v} := by
    have hpre : (RepairTranslation.translateEnvironment v) ⁻¹'
        {ω : Environment | inInfiniteCluster ω (0, 0)} =
        {ω : Environment | inInfiniteCluster ω v} := by
      ext ω
      change inInfiniteCluster (RepairTranslation.translateEnvironment v ω) (0, 0) ↔
        inInfiniteCluster ω v
      have hv : (0, 0) + v = v := by
        change (0 : Vertex) + v = v
        exact zero_add v
      simpa only [hv] using RepairTranslation.inInfiniteCluster_translate v ω (0, 0)
    rw [← hpre]
    exact (RepairTranslation.translateEnvironmentEquiv v).measurable hzero
  have hunion : AnyInfinite = ⋃ v : Vertex, {ω : Environment | inInfiniteCluster ω v} := by
    ext ω
    simp [AnyInfinite]
  rw [hunion]
  exact MeasurableSet.iUnion hroot

end Q23.RepairPercolation.Harris.Tail
#print axioms Q23.RepairPercolation.Harris.Tail.any_infinite_measurable
