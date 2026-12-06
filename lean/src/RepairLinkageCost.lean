import RepairLinkageCostData

open Set
namespace Q23.Repair

/-- Actual finite-edge cost: retaining only old paid edges and losing one
strictly decreases cost. Free edges may be added without restriction. -/
theorem linkageOffCircleCost_lt_of_paid_edge_removed {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n)
    (L K : PathLinkage G)
    (hsub : ∀ e, (∃ i, e ∈ (K.path i).edgeSet) → e ∉ nestedCircleEdges C →
      ∃ i, e ∈ (L.path i).edgeSet)
    (e : G.Edge) (hL : ∃ i, e ∈ (L.path i).edgeSet)
    (hK : ¬ ∃ i, e ∈ (K.path i).edgeSet) (hfree : e ∉ nestedCircleEdges C) :
    linkageOffCircleCost C K < linkageOffCircleCost C L := by
  classical
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  let paid (P : PathLinkage G) :=
    Finset.univ.filter (fun e => (∃ i, e ∈ (P.path i).edgeSet) ∧ e ∉ nestedCircleEdges C)
  change (paid K).card < (paid L).card
  have h₁ : paid K ⊆ paid L := by
    intro f hf
    have ha := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub f ha.1 ha.2,ha.2⟩
  have h₂ : ¬ paid L ⊆ paid K := by
    intro hj
    exact hK ((Finset.mem_filter.mp (hj (Finset.mem_filter.mpr
      ⟨Finset.mem_univ e,hL,hfree⟩))).2.1)
  exact Finset.card_lt_card (ssubset_of_subset_not_subset h₁ h₂)

/-- Replace one entire linkage path, keeping its actual endpoint pair.
The inputs audit the resulting cost by physical edges, not total length. -/
theorem CheapestPairedLinkage.no_replacement {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n)
    (L : PathLinkage G) (hcheap : CheapestPairedLinkage C L)
    (i : Fin L.count) (P : GraphPath G)
    (hstart : P.start = (L.path i).start) (hfinish : P.finish = (L.path i).finish)
    (hdisj : ∀ j, j ≠ i → Disjoint P.vertexSet (L.path j).vertexSet)
    (hsub : P.edgeSet ⊆ (L.path i).edgeSet ∪ nestedCircleEdges C)
    (e : G.Edge) (he : e ∈ (L.path i).edgeSet) (hP : e ∉ P.edgeSet)
    (hfree : e ∉ nestedCircleEdges C) : False := by
  let K : PathLinkage G := {
    count := L.count
    path := Function.update L.path i P
    disjoint_vertices := by
      intro j k hjk
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, Function.update_of_ne hjk.symm]
        exact hdisj k hjk.symm
      · by_cases hk : k = i
        · subst k
          rw [Function.update_of_ne hj, Function.update_self]
          exact (hdisj j hj).symm
        · rw [Function.update_of_ne hj, Function.update_of_ne hk]
          exact L.disjoint_vertices j k hjk }
  have hk₁ : K.path i = P := Function.update_self i P L.path
  have hk₂ (j : Fin L.count) (h : j ≠ i) : K.path j = L.path j :=
    Function.update_of_ne h P L.path
  have hp : SameLinkagePairing L K := by
    refine ⟨Equiv.refl _,?_⟩
    intro j
    change ((_ : G.Vertex) = (K.path j).start ∧ _ = (K.path j).finish) ∨ _
    by_cases h : j = i
    · subst j
      rw [hk₁]
      exact Or.inl ⟨hstart.symm,hfinish.symm⟩
    · rw [hk₂ j h]
      exact Or.inl ⟨rfl,rfl⟩
  apply (not_lt_of_ge (hcheap K hp))
  refine linkageOffCircleCost_lt_of_paid_edge_removed C L K ?_ e ⟨i,he⟩ ?_ hfree
  · rintro f ⟨j,hj⟩ hfree'
    by_cases h : j = i
    · subst j
      rw [hk₁] at hj
      exact ⟨i,(hsub hj).resolve_right hfree'⟩
    · exact ⟨j,hk₂ j h ▸ hj⟩
  · rintro ⟨j,hj⟩
    by_cases h : j = i
    · subst j
      exact hP (hk₁ ▸ hj)
    · have hsrc (p : GraphPath G) (h : e ∈ p.edgeSet) : G.src e ∈ p.vertexSet := by
        obtain ⟨k,rfl⟩ := h
        rcases p.incidence k with ⟨hs,_⟩|⟨hs,_⟩
        · exact ⟨k.castSucc,hs.symm⟩
        · exact ⟨k.succ,hs.symm⟩
      exact Set.disjoint_left.mp (L.disjoint_vertices i j (fun he => h he.symm)) (hsrc _ he)
        (hsrc _ (hk₂ j h ▸ hj))

#print axioms linkageOffCircleCost_lt_of_paid_edge_removed
#print axioms CheapestPairedLinkage.no_replacement
end Q23.Repair
