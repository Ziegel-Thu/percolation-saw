import RepairNormalizationChargeData

namespace Q23.Repair.Normalization

theorem quotientCharge_lt_length_of_missing {H : FiniteMultigraph}
    (S0 Q : GraphCycle H) (e : H.Edge) (heS : e ∈ S0.edgeSet) (heQ : e ∉ Q.edgeSet) :
    quotientCharge S0 Q < S0.length := by
  classical
  let E0 : Finset H.Edge := Finset.univ.image S0.edge
  have he0 : e ∈ E0 := by
    obtain ⟨i, rfl⟩ := heS
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hstrict : (E0.filter fun f => f ∈ Q.edgeSet) ⊂ E0 :=
    Finset.filter_ssubset.mpr ⟨e, he0, heQ⟩
  calc
    quotientCharge S0 Q = (E0.filter fun f => f ∈ Q.edgeSet).card := rfl
    _ < E0.card := Finset.card_lt_card hstrict
    _ = S0.length := by
      dsimp only [E0]
      rw [Finset.card_image_of_injective _ S0.edge_injective]
      simp


end Q23.Repair.Normalization
#print axioms Q23.Repair.Normalization.quotientCharge_lt_length_of_missing
