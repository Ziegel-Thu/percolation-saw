import RepairHarrisGeometryArmLimit

open Set MeasureTheory Topology Filter
namespace Q23.RepairPercolation.Harris

/-- A finite intersection of the increasing side non-arm events increases. -/
theorem square_miss_cutoff_monotone (lo hi : ℤ) :
    Monotone (SquareMissCutoff lo hi) := by
  intro m n hmn ω hω
  simp only [SquareMissCutoff, Set.mem_iInter] at hω ⊢
  intro s hs
  exact hω s (square_arm_cutoff_antitone lo hi s hmn hs)

/-- A common cutoff for four finite side-root families gives the exact joint
non-arm event, including degenerate integer squares. -/
theorem square_miss_eq_iUnion_cutoff (lo hi : ℤ) :
    SquareMiss lo hi = ⋃ m : ℕ, SquareMissCutoff lo hi m := by
  unfold SquareMiss SquareMissCutoff
  simp_rw [square_arm_compl_eq_iUnion_cutoff]
  apply (Set.iUnion_iInter_of_monotone ?_).symm
  intro s m n hmn
  exact compl_subset_compl.mpr (square_arm_cutoff_antitone lo hi s hmn)

/-- Joint complement continuity: no positive-association theorem and no
infinite-cluster existence or uniqueness is used in this limit. -/
theorem square_miss_cutoff_limit (p : ℝ) (lo hi : ℤ) :
    Tendsto (fun m : ℕ => (percolationMeasure p (SquareMissCutoff lo hi m)).toReal)
      atTop (𝓝 (percolationMeasure p (SquareMiss lo hi)).toReal) := by
  have hmeasure := tendsto_measure_iUnion_atTop (μ := percolationMeasure p)
    (square_miss_cutoff_monotone lo hi)
  rw [← square_miss_eq_iUnion_cutoff lo hi] at hmeasure
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeasure

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.square_miss_cutoff_limit
