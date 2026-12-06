import RepairCombingData
import RepairPathOps

open Set

namespace Q23.Repair

/-- Replacements in the original graph, viewed before splicing.  The trace records
all points of the replacement paths in the central open band. -/
structure PositiveRiverReplacements {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s k : ℕ} (R : RailedAnnulus A a s) (S : GraphCycle G)
    (river : Fin k → GraphPath G) (b : ℕ) (hfit : 2 * b + 2 ≤ a) where
  path : Fin k → GraphPath G
  start_eq : ∀ i, (path i).start = (river i).start
  finish_eq : ∀ i, (path i).finish = (river i).finish
  avoids_retained : ∀ i,
    Disjoint ((path i).vertexSet \ {(path i).start, (path i).finish})
      (riverRetainedVertices S river)
  only_endpoint_intersections : ∀ i j, i ≠ j →
    Disjoint ((path i).vertexSet \ {(path i).start, (path i).finish})
      (path j).vertexSet
  edges_disjoint : ∀ i j, i ≠ j → Disjoint (path i).edgeSet (path j).edgeSet
  edges_avoid_retained : ∀ i, Disjoint (path i).edgeSet (riverRetainedEdges S river)
  selected : Finset (Fin s)
  selected_card : selected.card = k
  trace : (⋃ i, A.drawing.pathImage (path i)) ∩ R.toWeakRailedAnnulus.trimOpen b hfit =
    (⋃ j ∈ selected, A.drawing.pathImage (R.rail j)) ∩
      R.toWeakRailedAnnulus.trimOpen b hfit

private theorem graphImage_union_family {G : FiniteMultigraph} (d : LocalDrawing G)
    {k : ℕ} (V : Set G.Vertex) (E : Set G.Edge) (P : Fin k → GraphPath G) :
    d.graphImage (V ∪ ⋃ i, (P i).vertexSet) (E ∪ ⋃ i, (P i).edgeSet) =
      d.graphImage V E ∪ ⋃ i, d.pathImage (P i) := by
  ext x
  simp only [LocalDrawing.graphImage, LocalDrawing.pathImage, Set.mem_union, Set.mem_image,
    Set.mem_iUnion]
  constructor
  · rintro (⟨v, hv | ⟨i, hi⟩, rfl⟩ | ⟨e, he | ⟨i, hi⟩, hxe⟩)
    · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr ⟨i, Or.inl ⟨v, hi, rfl⟩⟩
    · exact Or.inl (Or.inr ⟨e, he, hxe⟩)
    · exact Or.inr ⟨i, Or.inr ⟨e, hi, hxe⟩⟩
  · rintro ((⟨v, hv, rfl⟩ | ⟨e, he, hx⟩) | ⟨i, ⟨v, hv, rfl⟩ | ⟨e, he, hx⟩⟩)
    · exact Or.inl ⟨v, Or.inl hv, rfl⟩
    · exact Or.inr ⟨e, Or.inl he, hx⟩
    · exact Or.inl ⟨v, Or.inr ⟨i, hv⟩, rfl⟩
    · exact Or.inr ⟨e, Or.inr ⟨i, he⟩, hx⟩

/-- Cycle-family assembly and its geometric audit; the only splicing input is
an ordered family of physical graph paths, with its exact vertex and edge supports. -/
theorem positiveRiver_assemble {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {T : Set G.Vertex}
    {R : RailedAnnulus A a s} {S : GraphCycle G} (ha : 22 * tau N + 36 ≤ a)
    (cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha))
    (hTretained : T ⊆ riverRetainedVertices S cut.river)
    (rep : PositiveRiverReplacements R S cut.river
      (8 * tau N + 10) (combing_route_fit N a ha))
    {k : ℕ} (F : GraphPathCycleFamily G k)
    (hv : (⋃ i, (F.path i).vertexSet) =
      riverRetainedVertices S cut.river ∪ ⋃ i, (rep.path i).vertexSet)
    (he : (⋃ i, (F.path i).edgeSet) =
      riverRetainedEdges S cut.river ∪ ⋃ i, (rep.path i).edgeSet) :
    ∃ S₁ : GraphCycle G, TerminalCycle G T S₁ ∧
      riverRetainedEdges S cut.river ⊆ S₁.edgeSet ∧
      ∃ selected : Finset (Fin s), selected.card = cut.count ∧
        StraightInBand R (8 * tau N + 10) (combing_route_fit N a ha) S₁ selected := by
  obtain ⟨S₁, hV, hE⟩ := graphCycle_of_path_cycle_family F
  simp only [← Set.iUnion_setOf] at hV hE
  change S₁.vertexSet = (⋃ i, (F.path i).vertexSet) at hV
  change S₁.edgeSet = (⋃ i, (F.path i).edgeSet) at hE
  rw [hv] at hV
  rw [he] at hE
  refine ⟨S₁, ?_, ?_, rep.selected, rep.selected_card, ?_⟩
  · exact fun _ ht => hV.symm ▸ (Or.inl (hTretained ht))
  · exact fun _ ht => hE.symm ▸ (Or.inl ht)
  rw [StraightInBand, LocalDrawing.cycleImage, hV, hE, graphImage_union_family, ← rep.trace]
  have hsub : R.toWeakRailedAnnulus.trimOpen (8 * tau N + 10) (combing_route_fit N a ha) ⊆
      R.toWeakRailedAnnulus.trimClosed (2 * tau N + 4) (combing_cut_fit N a ha) :=
    (combing_trimOpen_mono R _ _ (combing_cut_fit N a ha) (combing_route_fit N a ha)
      (by omega)).trans (combing_trimOpen_subset_trimClosed R _ (combing_cut_fit N a ha))
  ext x
  constructor
  · rintro ⟨hx | hx, hb⟩
    · exact (Set.disjoint_left.mp cut.retained_avoids_trim hx (hsub hb)).elim
    · exact ⟨hx, hb⟩
  · rintro ⟨hx, hb⟩
    exact ⟨Or.inr hx, hb⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_assemble
