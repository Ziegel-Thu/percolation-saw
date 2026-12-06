import RepairHarrisGeometryArmLimit
import RepairHarrisUniqueMeasurable

open Set MeasureTheory Filter Topology
namespace Q23.RepairPercolation.Harris

theorem no_infinite_box_measurable (n : ℕ) : MeasurableSet (NoInfiniteInBox n) := by
  have heq : NoInfiniteInBox n = ⋂ v : Vertex,
      ⋂ (_hv : v ∈ box (0, 0) (n : ℝ)), {ω : Environment | ¬ inInfiniteCluster ω v} := by
    ext ω
    simp [NoInfiniteInBox]
  rw [heq]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    (infiniteRoot_event_measurable v).compl

theorem no_infinite_box_antitone : Antitone NoInfiniteInBox := by
  intro m n hmn ω hω v hv
  apply hω v
  exact (mem_originBoxVertices n v).mp
    (arm_origin_boxes_mono hmn ((mem_originBoxVertices m v).mpr hv))

/-- The boxes exhaust every lattice root; no countability claim about the
environment space is involved. -/
theorem no_infinite_box_iInter : (⋂ n : ℕ, NoInfiniteInBox n) = AnyInfiniteᶜ := by
  ext ω
  constructor
  · intro hall
    rintro ⟨v, hinf⟩
    obtain ⟨n, hn⟩ := arm_finite_set_in_box ({v} : Set Vertex) (Set.finite_singleton v)
    have hv : v ∈ box (0, 0) (n : ℝ) :=
      (mem_originBoxVertices n v).mp (hn (by simp))
    exact Set.mem_iInter.mp hall n v hv hinf
  · intro hnone
    apply Set.mem_iInter.mpr
    intro n v _hv hinf
    exact hnone ⟨v, hinf⟩

/-- From-above measure continuity of the actual decreasing no-root events. -/
theorem no_infinite_box_probability_tendsto_zero (p : ℝ)
    (ha : ∀ᵐ ω ∂percolationMeasure p, ω ∈ AnyInfinite) :
    Tendsto (fun n : ℕ => (percolationMeasure p (NoInfiniteInBox n)).toReal)
      atTop (𝓝 0) := by
  have hmeasure := tendsto_measure_iInter_atTop (μ := percolationMeasure p)
    (fun n => (no_infinite_box_measurable n).nullMeasurableSet)
    no_infinite_box_antitone ⟨0, measure_ne_top _ _⟩
  rw [no_infinite_box_iInter] at hmeasure
  have hz : percolationMeasure p AnyInfiniteᶜ = 0 := ae_iff.mp ha
  rw [hz] at hmeasure
  simpa only [ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeasure

/-- Under almost-sure global existence, a sufficiently large finite box
contains an infinite-cluster root with probability arbitrarily close to one.
This statement concerns the original environment law, not a conditioned law. -/
theorem no_infinite_box_small (p : ℝ)
    (ha : ∀ᵐ ω ∂percolationMeasure p, ω ∈ AnyInfinite)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, (percolationMeasure p (NoInfiniteInBox n)).toReal < δ := by
  exact ((no_infinite_box_probability_tendsto_zero p ha).eventually
    (eventually_lt_nhds hδ)).exists

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.no_infinite_box_small
