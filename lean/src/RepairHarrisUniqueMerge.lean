import RepairHarrisUniqueMergeAux

namespace Q23.RepairPercolation.Harris

/-- Pure finite-modification graph lemma. Opening the edges of a finite lattice
path between two distinct infinite clusters strictly reduces a FINITE cluster
count: no new infinite component can be formed from finitely many finite old
components. No stationarity, probability, or percolation threshold is assumed. -/
theorem finite_count_stability_implies_unique (ω : Environment)
    (hfinite : clusterCount ω ≠ ⊤)
    (hstable : ∀ I : Finset Edge,
      clusterCount (forceFinite I (fun _ => true) ω) = clusterCount ω) :
    UniqueInfinite ω := by
  obtain ⟨I, hI⟩ := finite_opening_unique_of_finite_count ω hfinite
  apply (uniqueInfinite_iff_count_le_one ω).2
  rw [← hstable I]
  exact (uniqueInfinite_iff_count_le_one _).1 hI

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.finite_count_stability_implies_unique
