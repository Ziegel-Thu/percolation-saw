import RepairHarrisTailData

open Filter MeasureTheory
namespace Q23.RepairPercolation.Harris.Tail

/-- Exact sigma-lattice bridge: each cofinite J is the complement of a finite
I; measurability in every such sigma space gives the iInf/limsup tail sigma.
This is NOT an assertion about arbitrary intersections of events. -/
theorem measurable_in_tail_of_outside_support
    (E : Set Environment) (htail : OutsideSupported E) :
    MeasurableSet[edgeTailSigma] E := by
  classical
  rw [edgeTailSigma, Filter.limsup_eq_iInf_iSup]
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro J
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro hJ
  change Exploration.EventSupported J E
  have hf : Jᶜ.Finite := Filter.mem_cofinite.mp hJ
  let I : Finset Edge := hf.toFinset
  have hI : ((I : Set Edge)ᶜ) = J := by
    ext e
    simp [I]
  simpa only [hI] using htail I

/-- Direct application of the EXISTING abstract Kolmogorov 0-1 theorem.
Index Edge, filter cofinite, finite-subset directed cover: no enumeration,
order on Edge, general ergodicity theory, or fixed-root tail assumption is used. -/
theorem zero_one_of_tail_measurable (p : ℝ) (E : Set Environment)
    (hE : MeasurableSet[edgeTailSigma] E) :
    percolationMeasure p E = 0 ∨ percolationMeasure p E = 1 := by
  classical
  have hle (e : Edge) : edgeSigma e ≤ (inferInstance : MeasurableSpace Environment) :=
    (measurable_pi_apply e).comap_le
  have hindep : ProbabilityTheory.iIndep edgeSigma (percolationMeasure p) :=
    (percolationMeasure_iIndepFun p).iIndep
  exact ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup
    (f := (Filter.cofinite : Filter Edge)) (p := fun J : Set Edge => J.Finite)
    (ns := fun I : Finset Edge => (I : Set Edge)) hle hindep
    (fun J hJ => hJ.compl_mem_cofinite)
    (by
      intro I J
      refine ⟨I ∪ J, ?_, ?_⟩
      · intro e he
        exact Finset.mem_union.mpr (Or.inl he)
      · intro e he
        exact Finset.mem_union.mpr (Or.inr he))
    (fun I => I.finite_toSet)
    (fun e => ⟨{e}, by simp⟩) hE

/-- Convert mass one to a.e. membership using ACTUAL ambient measurability. -/
theorem zero_or_ae_of_zero_one (p : ℝ) (E : Set Environment) (hE : MeasurableSet E)
    (h01 : percolationMeasure p E = 0 ∨ percolationMeasure p E = 1) :
    percolationMeasure p E = 0 ∨ ∀ᵐ ω ∂percolationMeasure p, ω ∈ E := by
  rcases h01 with hzero | hone
  · exact Or.inl hzero
  · right
    rw [ae_iff]
    change percolationMeasure p Eᶜ = 0
    rw [prob_compl_eq_one_sub hE, hone, tsub_self]

end Q23.RepairPercolation.Harris.Tail
#print axioms Q23.RepairPercolation.Harris.Tail.measurable_in_tail_of_outside_support
#print axioms Q23.RepairPercolation.Harris.Tail.zero_one_of_tail_measurable
#print axioms Q23.RepairPercolation.Harris.Tail.zero_or_ae_of_zero_one
