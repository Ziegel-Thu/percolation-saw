import RepairCombingCutAnnularNormalizationLift

open Set
namespace Q23.Repair
namespace AnnularContactFiber

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}

private theorem branch_outside_singleton (v : G.Vertex) (hvS : v ∈ S.vertexSet)
    (hv : A.drawing.vertexPoint v ∉ A.closedRegion) :
    (B.branch (B.annularBranchAt v hvS)).vertexSet = {v} := by
  let i := B.annularBranchAt v hvS
  have hmem := B.annularBranchAt_mem v hvS
  have hl : (B.branch i).length = 0 := by
    by_contra hn
    have hh := annular_work_branch_boundary R B i (by omega)
      (Or.inl ⟨v,hmem,rfl⟩)
    exact hv ⟨combing_openDisk_subset_closedDisk _ hh.1,
      fun h => hh.2 (combing_openDisk_subset_closedDisk _ h)⟩
  change (B.branch (B.annularBranchAt v hvS)).length = 0 at hl
  ext w
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨j,hj⟩ := hmem
    have he : k = j := Fin.ext (by have := k.isLt; have := j.isLt; omega)
    rw [he,hj]
    exact mem_singleton _
  · intro h
    exact (mem_singleton_iff.mp h).symm ▸ hmem

private theorem paid_eq_of_min_and_subset (T : Set G.Vertex)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    (L : GraphCycle G) (hL : TerminalCycle G T L)
    (hsub : L.edgeSet \ annularWorkZeroEdges R ⊆ S.edgeSet \ annularWorkZeroEdges R) :
    L.edgeSet \ annularWorkZeroEdges R = S.edgeSet \ annularWorkZeroEdges R := by
  classical
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  let f (C : GraphCycle G) : Finset G.Edge :=
    Finset.univ.filter fun e => e ∈ C.edgeSet ∧ e ∉ annularWorkZeroEdges R
  have hcard : (f S).card ≤ (f L).card := hmin L hL
  have hm (C : GraphCycle G) (e : G.Edge) : e ∈ f C ↔ e ∈ C.edgeSet \ annularWorkZeroEdges R := by
    simp [f]
  have he : f L = f S := Finset.eq_of_subset_of_card_le
    (fun e he => (hm S e).mpr (hsub ((hm L e).mp he))) hcard
  ext e
  rw [← hm,← hm,he]

private theorem retained_lift_paid_edges (hspan : S.vertexSet = univ)
    (Q : GraphCycle (B.annularQuotient hspan))
    (hret : (show Set G.Edge from Q.edgeSet) ⊆ annularNormalizationRetained R S)
    (T : Set G.Vertex) (hST : TerminalCycle G T S)
    (hout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (hQT : ∀ t (ht : t ∈ T), B.annularBranchAt t (hST ht) ∈ Q.vertexSet) :
    ∃ L : GraphCycle G, TerminalCycle G T L ∧
      L.edgeSet \ annularWorkZeroEdges R = (show Set G.Edge from Q.edgeSet) \ annularWorkZeroEdges R ∧
      L.edgeSet \ annularWorkZeroEdges R ⊆ S.edgeSet \ annularWorkZeroEdges R := by
  have hd : Disjoint (show Set G.Edge from Q.edgeSet) (S.edgeSet ∩ annularWorkZeroEdges R) := by
    apply disjoint_left.mpr
    intro e he h
    exact (hret he).elim (fun x => x.2 h.2) (fun x => x.2 h.1)
  obtain ⟨L,hL₁,hL₂,hM⟩ := B.annular_simple_cycle_lift hspan Q hd
  refine ⟨L,?_,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,hv'⟩ := hM _ (hQT t ht)
    rw [branch_outside_singleton t (hST ht) (hout t ht),mem_singleton_iff] at hv
    exact hv ▸ hv'
  · apply subset_antisymm
    · rintro e ⟨he,hpaid⟩
      exact ⟨(hL₂ he).resolve_right (fun h => hpaid h.2),hpaid⟩
    · exact fun e h => ⟨hL₁ h.1,h.2⟩
  · rintro e ⟨he,hpaid⟩
    have hq := (hL₂ he).resolve_right (fun h => hpaid h.2)
    exact (hret hq).resolve_right (fun h => hpaid h.1)

/-- In the exact retained graph, cheapest old terminal cycle gives a *unique*
spanning quotient source. Optional non-source work-row loops do not alter
lifting, because no such loop can be traversed in a simple quotient cycle. -/
theorem normalized_retained_unique_spanning (hspan : S.vertexSet = univ)
    (O : PendantGraphInput.SpliceOrder B) (T : Set G.Vertex)
    (hST : TerminalCycle G T S) (hout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C) :
    let H := B.annularQuotient hspan
    let E : Set H.Edge := (show Set G.Edge from annularNormalizationRetained R S)
    let S₀ := B.annularQuotientSource hspan O
    let ST := {x : (H.annularSection E).Vertex | ∃ (t : G.Vertex) (ht : t ∈ T), B.annularBranchAt t (hST ht) = x}
    ∃ hsub : S₀.edgeSet ⊆ E, UniqueSpanningCycle (H.annularSection E) ST (S₀.inAnnularSection hsub) := by
  dsimp only
  let H := B.annularQuotient hspan
  let E : Set H.Edge := (show Set G.Edge from annularNormalizationRetained R S)
  let S₀ := B.annularQuotientSource hspan O
  have hsub : S₀.edgeSet ⊆ E := by
    rw [B.annularQuotientSource_edges hspan O]
    exact fun _ h => Or.inl h
  have hfull := B.annularQuotientSource_spanning hspan O
  refine ⟨hsub,?_,?_,?_⟩
  · intro t _
    rw [GraphCycle.inAnnularSection_vertexSet,hfull]
    exact mem_univ _
  · rw [GraphCycle.inAnnularSection_vertexSet,hfull]; rfl
  · intro Q hQ
    let Q₀ := Q.fromAnnularSection
    have hQT (t : G.Vertex) (ht : t ∈ T) : B.annularBranchAt t (hST ht) ∈ Q₀.vertexSet :=
      hQ ⟨t,ht,rfl⟩
    have hret : Q₀.edgeSet ⊆ E := Q.fromAnnularSection_edgeSet
    obtain ⟨L,hLt,hPaid,hPaidSub⟩ := retained_lift_paid_edges hspan Q₀ hret T hST hout hQT
    have hm := paid_eq_of_min_and_subset T hmin L hLt hPaidSub
    have hBoth : S₀.edgeSet ⊆ Q₀.edgeSet := by
      rw [B.annularQuotientSource_edges hspan O,← hm,hPaid]
      exact sdiff_subset
    have hEq : S₀.edgeSet = Q₀.edgeSet := graphCycle_edgeSet_eq_of_edgeSet_subset _ _ hBoth
    ext e
    constructor
    · rintro ⟨i,rfl⟩
      have he : (H.annularSectionEdge E (Q.edge i)).val ∈ S₀.edgeSet := hEq.symm ▸ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := he
      refine ⟨j,(H.annularSectionEdge E).injective ?_⟩
      change (H.annularSectionEdge E) ((H.annularSectionEdge E).symm ⟨S₀.edge j,_⟩) = _
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext hj
    · rintro ⟨j,rfl⟩
      have he : S₀.edge j ∈ Q₀.edgeSet := hEq ▸ ⟨j,rfl⟩
      obtain ⟨i,hi⟩ := he
      refine ⟨i,(H.annularSectionEdge E).injective ?_⟩
      change _ = (H.annularSectionEdge E) ((H.annularSectionEdge E).symm ⟨S₀.edge j,_⟩)
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext hi

end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.normalized_retained_unique_spanning
