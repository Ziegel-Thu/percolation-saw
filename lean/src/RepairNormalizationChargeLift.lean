import RepairNormalizationChargeData

namespace Q23.Repair.Normalization

/-- Pointwise original-edge support containment yields the real lift-cost
bound, without replacing the physical original cost by an abstract charge. -/
theorem lift_cost_le_charge_of_positive_support {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} (C : NestedJordanCycles D r)
    (S : GraphCycle G) (S0 Q : GraphCycle H) (R : GraphCycle G)
    (M : ZeroBranchRouteChecks (H := H) C S) (P : PositiveOrigins C S S0 M)
    (hsupport : {e | e ∈ R.edgeSet ∧ e ∉ circleEdges C} ⊆
      P.origin '' {f : {f : H.Edge // f ∈ S0.edgeSet} | f.val ∈ Q.edgeSet}) :
    cycleOffCircleCost C R ≤ quotientCharge S0 Q := by
  classical
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  letI : Fintype H.Edge := inferInstanceAs (Fintype (Fin H.edgeCount))
  let A : Set G.Edge := {e | e ∈ R.edgeSet ∧ e ∉ circleEdges C}
  let B : Set {f : H.Edge // f ∈ S0.edgeSet} := {f | f.val ∈ Q.edgeSet}
  have hA : A.ncard = cycleOffCircleCost C R := by
    have heq : A = ((Finset.univ.filter (fun e : G.Edge =>
        e ∈ R.edgeSet ∧ e ∉ nestedCircleEdges C) : Finset G.Edge) : Set G.Edge) := by
      ext e
      simp only [A, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, circleEdges, nestedCircleEdges]
    rw [heq, Set.ncard_coe_finset]
    rfl
  have hB : B.ncard = quotientCharge S0 Q := by
    have heq : (Subtype.val '' B : Set H.Edge) =
        (((Finset.univ.image S0.edge).filter fun e => e ∈ Q.edgeSet :
          Finset H.Edge) : Set H.Edge) := by
      ext e
      simp only [Set.mem_image, B, Set.mem_setOf_eq, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨f, hfS⟩, hfQ, rfl⟩
        exact ⟨hfS, hfQ⟩
      · rintro ⟨hfS, hfQ⟩
        exact ⟨⟨e, hfS⟩, hfQ, rfl⟩
    calc
      B.ncard = (Subtype.val '' B : Set H.Edge).ncard :=
        (Set.ncard_image_of_injective B Subtype.val_injective).symm
      _ = quotientCharge S0 Q := by
        rw [heq, Set.ncard_coe_finset]
        rfl
  calc
    cycleOffCircleCost C R = A.ncard := hA.symm
    _ ≤ (P.origin '' B).ncard := Set.ncard_le_ncard hsupport (Set.toFinite _)
    _ = B.ncard := Set.ncard_image_of_injective B P.origin.injective
    _ = quotientCharge S0 Q := hB


end Q23.Repair.Normalization
#print axioms Q23.Repair.Normalization.lift_cost_le_charge_of_positive_support
