import RepairHarrisCommonExitCylinderSupport

open Set Filter MeasureTheory
open scoped Topology
namespace Q23.RepairPercolation.Harris

theorem commonMiss_eq_iUnion_cutoff (n : ℕ) (d : Bool) :
    CommonMiss n d = ⋃ m : ℕ, CommonMissCutoff n d m := by
  classical
  ext ω
  simp only [CommonMiss,CommonMissCutoff,mem_iInter,mem_iUnion]
  simp_rw [commonExit_eq_iInter_cutoff,compl_iInter,mem_iUnion]
  constructor
  · intro h
    choose m hm using h
    let M := Finset.univ.sup m
    refine ⟨M,fun s H => hm s ?_⟩
    exact commonExitCutoff_antitone n d s (Finset.le_sup (f := m) (Finset.mem_univ s)) H
  · rintro ⟨m,hm⟩ s
    exact ⟨m,hm s⟩

private theorem commonMissCutoff_mono (n : ℕ) (d : Bool) :
    Monotone (CommonMissCutoff n d) := by
  intro i j hij ω hω
  exact mem_iInter.mpr fun s h => (mem_iInter.mp hω s)
    (commonExitCutoff_antitone n d s hij h)

/-- Both the marginal and simultaneous cutoff probabilities converge
to the corresponding true last-exit events (and not just a drift of
the finite witnesses). -/
theorem actual_common_exit_probability_limits : CommonExitProbabilityLimits := by
  intro n d
  let μ := percolationMeasure (1/2)
  refine ⟨fun s => ?_,?_⟩
  · have h : Monotone (fun m => (CommonExitCutoff n d s m)ᶜ) :=
      fun i j hij => compl_subset_compl.mpr (commonExitCutoff_antitone n d s hij)
    have e : (CommonExit n d s)ᶜ = ⋃ m : ℕ, (CommonExitCutoff n d s m)ᶜ := by
      rw [commonExit_eq_iInter_cutoff,compl_iInter]
    change Tendsto (fun m => (μ (CommonExitCutoff n d s m)ᶜ).toReal) atTop
      (𝓝 (μ (CommonExit n d s)ᶜ).toReal)
    rw [e]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop h)
  · change Tendsto (fun m => (μ (CommonMissCutoff n d m)).toReal) atTop
      (𝓝 (μ (CommonMiss n d)).toReal)
    rw [commonMiss_eq_iUnion_cutoff]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (commonMissCutoff_mono n d))

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.commonMiss_eq_iUnion_cutoff
#print axioms Q23.RepairPercolation.Harris.actual_common_exit_probability_limits
