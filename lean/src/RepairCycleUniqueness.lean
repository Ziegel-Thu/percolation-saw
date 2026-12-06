import RepairPlane

namespace Q23.Repair

/-- A spanning simple cycle contained edge-for-edge in another simple cycle
already equals it. Actual edge identities are used, including a 2-edge
multigraph cycle. No planar drawing or simplicity of the ambient graph. -/
theorem spanning_cycle_edgeSet_eq_of_subset {G : FiniteMultigraph}
    (S Q : GraphCycle G) (hspan : S.vertexSet = Set.univ)
    (hsub : S.edgeSet ⊆ Q.edgeSet) : Q.edgeSet = S.edgeSet := by
  classical
  letI : Fintype G.Vertex := inferInstanceAs (Fintype (Fin G.vertexCount))
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  have hSsurj : Function.Surjective S.vertex := by
    intro v
    have hv : v ∈ S.vertexSet := hspan.symm ▸ Set.mem_univ v
    exact hv
  have hSlen : S.length = G.vertexCount := by
    have hc := Fintype.card_of_bijective ⟨S.vertex_injective, hSsurj⟩
    change Fintype.card (Fin S.length) = Fintype.card (Fin G.vertexCount) at hc
    simpa only [Fintype.card_fin] using hc
  have hQlen : Q.length ≤ G.vertexCount := by
    have hc := Fintype.card_le_of_injective Q.vertex Q.vertex_injective
    change Fintype.card (Fin Q.length) ≤ Fintype.card (Fin G.vertexCount) at hc
    simpa only [Fintype.card_fin] using hc
  let edges (C : GraphCycle G) : Finset G.Edge := Finset.univ.image C.edge
  have hcard (C : GraphCycle G) : (edges C).card = C.length := by
    dsimp only [edges]
    rw [Finset.card_image_of_injective _ C.edge_injective]
    simp
  have hsubFin : edges S ⊆ edges Q := by
    intro e he
    simp only [edges, Finset.mem_image, Finset.mem_univ, true_and] at he ⊢
    exact hsub he
  have heq : edges S = edges Q := Finset.eq_of_subset_of_card_le hsubFin (by
    rw [hcard Q, hcard S]
    omega)
  ext e
  have hm : e ∈ edges Q ↔ e ∈ edges S := by rw [heq]
  simpa only [edges, Finset.mem_image, Finset.mem_univ, true_and,
    GraphCycle.edgeSet, Set.mem_range] using hm

/-- The independent minimum-cost/lift argument used by local normalization.
Missing an actual S' edge must give a strictly cheaper true terminal lift;
geometry must separately construct that lift, not assume uniqueness. -/
theorem unique_spanning_of_cheapest_lift {G H : FiniteMultigraph}
    (T : Set G.Vertex) (T' : Set H.Vertex) (S : GraphCycle G) (S' : GraphCycle H)
    (cost : GraphCycle G → ℕ)
    (hmin : ∀ Q : GraphCycle G, TerminalCycle G T Q → cost S ≤ cost Q)
    (hterminal : TerminalCycle H T' S') (hspan : S'.vertexSet = Set.univ)
    (lift : GraphCycle H → GraphCycle G)
    (hlift : ∀ Q : GraphCycle H, TerminalCycle H T' Q → TerminalCycle G T (lift Q))
    (hcheaper : ∀ Q : GraphCycle H, TerminalCycle H T' Q →
      ¬ S'.edgeSet ⊆ Q.edgeSet → cost (lift Q) < cost S) :
    UniqueSpanningCycle H T' S' := by
  refine ⟨hterminal, hspan, ?_⟩
  intro Q hQ
  by_cases hsub : S'.edgeSet ⊆ Q.edgeSet
  · exact spanning_cycle_edgeSet_eq_of_subset S' Q hspan hsub
  · have hlt := hcheaper Q hQ hsub
    have hle := hmin (lift Q) (hlift Q hQ)
    omega

end Q23.Repair

#print axioms Q23.Repair.spanning_cycle_edgeSet_eq_of_subset
#print axioms Q23.Repair.unique_spanning_of_cheapest_lift
