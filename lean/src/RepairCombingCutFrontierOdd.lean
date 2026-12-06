import RepairCombingCutCycleIncidence

open Set
namespace Q23.Repair

local instance (G : FiniteMultigraph) : DecidableEq G.Edge :=
  inferInstanceAs (DecidableEq (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))

/-- Odd total label on an even actual frontier already occurs on a
simple original cycle, so there is no need to follow a chosen Euler
traversal through ambiguous visits at high-degree vertices. -/
theorem evenFrontier_odd_cycle {G : FiniteMultigraph} (E : Finset G.Edge)
    (hE : ∀ v, frontierDegreeParity E v = 0)
    (hloop : ∀ e ∈ E, G.src e ≠ G.dst e)
    (label : G.Edge → ZMod 2) (ho : (∑ e ∈ E, label e) ≠ 0) :
    ∃ C : GraphCycle G, C.edgeFinset ⊆ E ∧ (∑ e ∈ C.edgeFinset, label e) ≠ 0 := by
  classical
  revert hE hloop ho
  refine Finset.strongInductionOn E ?_
  intro E ih
  intro hE hloop ho
  have hne : E.Nonempty := by
    by_contra! h
    exact ho (by simp [h])
  obtain ⟨e,he⟩ := hne
  obtain ⟨C,heC,hCE⟩ := evenFrontier_cycle_of_edge E hE e he (hloop e he)
  by_cases hc : (∑ f ∈ C.edgeFinset, label f) = 0
  · let R := E \ C.edgeFinset
    have hR : R ⊂ E :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset,fun h =>
        ((Finset.mem_sdiff.mp (h.symm ▸ he)).2) heC⟩
    have hpar : ∀ v, frontierDegreeParity R v = 0 := by
      intro v
      have ht : frontierDegreeParity R v + frontierDegreeParity C.edgeFinset v =
          frontierDegreeParity E v := by
        apply Finset.sum_sdiff hCE
      rw [C.even_incidence v,hE v,add_zero] at ht
      exact ht
    have hOdd : (∑ f ∈ R, label f) ≠ 0 := by
      have ht := Finset.sum_sdiff hCE (f := label)
      rw [hc,add_zero] at ht
      exact fun h => ho (ht.symm.trans h)
    obtain ⟨K,hKR,hKO⟩ := ih R hR hpar
      (fun f hf => hloop f (Finset.sdiff_subset hf)) hOdd
    exact ⟨K,hKR.trans Finset.sdiff_subset,hKO⟩
  · exact ⟨C,hCE,hc⟩

end Q23.Repair
#print axioms Q23.Repair.evenFrontier_odd_cycle
