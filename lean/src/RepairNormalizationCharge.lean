import RepairNormalizationChargeMissing
import RepairNormalizationChargeOrigins
import RepairNormalizationChargeBase
import RepairNormalizationChargeLift
import RepairCycleUniqueness

namespace Q23.Repair.Normalization

/-- Actual finite-count/minimum parent consuming real original terminal lifts
and original off-circle physical edge support, not a supplied cost identity.
This is the cost branch later instantiated by the typed local reduction. -/
theorem unique_spanning_from_physical_lifts {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} (C : NestedJordanCycles D r)
    (T : Set G.Vertex) (T' : Set H.Vertex) (S : GraphCycle G) (S0 : GraphCycle H)
    (M : ZeroBranchRouteChecks (H := H) C S) (P : PositiveOrigins C S S0 M)
    (hmin : ∀ R : GraphCycle G, TerminalCycle G T R → cycleOffCircleCost C S ≤ cycleOffCircleCost C R)
    (hterminal : TerminalCycle H T' S0) (hspan : S0.vertexSet = Set.univ)
    (hlift : ∀ Q : GraphCycle H, TerminalCycle H T' Q →
      ∃ R : GraphCycle G, TerminalCycle G T R ∧
        {e | e ∈ R.edgeSet ∧ e ∉ circleEdges C} ⊆
          P.origin '' {f : {f : H.Edge // f ∈ S0.edgeSet} | f.val ∈ Q.edgeSet}) :
    UniqueSpanningCycle H T' S0 := by
  classical
  refine ⟨hterminal, hspan, ?_⟩
  intro Q hQ
  by_cases hsub : S0.edgeSet ⊆ Q.edgeSet
  · exact spanning_cycle_edgeSet_eq_of_subset S0 Q hspan hsub
  · have hmiss : ∃ e : H.Edge, e ∈ S0.edgeSet ∧ e ∉ Q.edgeSet := by
      simpa only [Set.not_subset] using hsub
    obtain ⟨e, heS, heQ⟩ := hmiss
    have hcharge := quotientCharge_lt_length_of_missing S0 Q e heS heQ
    obtain ⟨R, hRT, hsupport⟩ := hlift Q hQ
    have hbound := lift_cost_le_charge_of_positive_support C S S0 Q R M P hsupport
    have hbase := positive_origin_base_cost C S S0 M P
    have hleast := hmin R hRT
    omega

end Q23.Repair.Normalization

#print axioms Q23.Repair.Normalization.quotientCharge_lt_length_of_missing
#print axioms Q23.Repair.Normalization.unique_spanning_from_physical_lifts
