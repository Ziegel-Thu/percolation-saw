import RepairNormalizationData

namespace Q23.Repair.Normalization

/-- Exact original zero/one cost follows by counting the actual positive
physical-edge embedding; it is NOT stored as a field in the raw certificate. -/
theorem positive_origin_base_cost {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} (C : NestedJordanCycles D r)
    (S : GraphCycle G) (S0 : GraphCycle H) (M : ZeroBranchRouteChecks (H := H) C S)
    (P : PositiveOrigins C S S0 M) : cycleOffCircleCost C S = S0.length := by
  classical
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  let f : Fin S0.length → G.Edge := fun i =>
    P.origin ⟨S0.edge i, ⟨i, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply S0.edge_injective
    exact congrArg Subtype.val (P.origin.injective hij)
  have hsource (e : G.Edge) :
      e ∈ Set.range P.origin ↔ e ∈ S.edgeSet ∧ e ∉ nestedCircleEdges C := by
    rw [P.source_exact]
    rfl
  have heq :
      Finset.univ.filter (fun e : G.Edge => e ∈ S.edgeSet ∧ e ∉ nestedCircleEdges C) =
        Finset.univ.image f := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro he
      obtain ⟨⟨edge, hedge⟩, horigin⟩ := (hsource e).2 he
      have hex : ∃ i, S0.edge i = edge := hedge
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      have hsub : (⟨S0.edge i, ⟨i, rfl⟩⟩ : {f : H.Edge // f ∈ S0.edgeSet}) =
          ⟨edge, hedge⟩ := Subtype.ext hi
      simpa only [f, hsub] using horigin
    · rintro ⟨i, hi⟩
      apply (hsource e).1
      exact ⟨⟨S0.edge i, ⟨i, rfl⟩⟩, hi⟩
  calc
    cycleOffCircleCost C S =
        (Finset.univ.filter (fun e : G.Edge => e ∈ S.edgeSet ∧ e ∉ nestedCircleEdges C)).card := by
          unfold cycleOffCircleCost
          apply congrArg Finset.card
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    _ = (Finset.univ.image f).card := congrArg Finset.card heq
    _ = S0.length := by
      rw [Finset.card_image_of_injective _ hf]
      simp


end Q23.Repair.Normalization
#print axioms Q23.Repair.Normalization.positive_origin_base_cost
