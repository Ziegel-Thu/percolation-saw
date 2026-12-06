import RepairPositiveRiverWholeSpliceCut
import RepairPositiveRiverWholeSpliceIntervals

open Set
namespace Q23.Repair

/-- The simultaneous exact original-graph splice, including the empty cut.
One positive river is used as a seam; its complementary finite path holds
all other edge intervals simultaneously, so no transient cycle can block
a replacement with an interior which was scheduled to be removed. -/
theorem positiveRiver_exists_wholeSplice {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b c : ℕ} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {hfit : 2*b+2 ≤ a} {hroute : 2*c+2 ≤ a}
    (ha : 5 ≤ a) (cut : AnnularRiverCut R S b hfit)
    (rep : PositiveRiverReplacements R S cut.river c hroute) :
    ∃ S₁ : GraphCycle G,
      S₁.vertexSet = riverRetainedVertices S cut.river ∪ ⋃ i, (rep.path i).vertexSet ∧
      S₁.edgeSet = riverRetainedEdges S cut.river ∪ ⋃ i, (rep.path i).edgeSet := by
  classical
  by_cases hn : 0 < cut.count
  · let j₀ : Fin cut.count := ⟨0,hn⟩
    let old₀ := cut.river j₀
    let new₀ := rep.path j₀
    obtain ⟨B,hBp,hBs,hBf,hBEdges,hBVertices⟩ :=
      graphPath_exists_exact_cycle_complement S old₀ (cut.river_nontrivial j₀)
        (cut.river_vertices_in_cycle j₀) (cut.river_edges_in_cycle j₀)
    let I := {i : Fin cut.count // i ≠ j₀}
    let old : I → GraphPath G := fun i => cut.river i.val
    let new : I → GraphPath G := fun i => rep.path i.val
    have hBV (i : I) : (old i).vertexSet ⊆ B.vertexSet := by
      intro v hv
      rw [hBVertices]
      refine ⟨cut.river_vertices_in_cycle _ hv,?_⟩
      exact fun h => disjoint_left.mp (cut.rivers_meet_only_at_ends j₀ i.val (Ne.symm i.property)) h hv
    have hBE (i : I) : (old i).edgeSet ⊆ B.edgeSet := by
      intro e he
      rw [hBEdges]
      exact ⟨cut.river_edges_in_cycle _ he,fun h =>
        disjoint_left.mp (cut.rivers_edge_disjoint ha j₀ i.val (Ne.symm i.property)) h he⟩
    have hRv : B.vertexSet \ ⋃ i, (old i).vertexSet \ {(old i).start,(old i).finish} =
        riverRetainedVertices S cut.river := by
      rw [hBVertices]
      ext v
      simp only [riverRetainedVertices,mem_sdiff,mem_iUnion,not_exists]
      constructor
      · rintro ⟨⟨hv,hv₀⟩,hvrest⟩
        refine ⟨hv,fun j => ?_⟩
        by_cases hj : j = j₀
        · exact hj ▸ hv₀
        · exact hvrest ⟨j,hj⟩
      · rintro ⟨hv,hall⟩
        exact ⟨⟨hv,hall j₀⟩,fun j => hall j.val⟩
    have hRe : B.edgeSet \ ⋃ i, (old i).edgeSet = riverRetainedEdges S cut.river := by
      rw [hBEdges]
      ext e
      simp only [riverRetainedEdges,mem_sdiff,mem_iUnion,not_exists]
      constructor
      · rintro ⟨⟨he,he₀⟩,herest⟩
        refine ⟨he,fun j => ?_⟩
        by_cases hj : j = j₀
        · exact hj ▸ he₀
        · exact herest ⟨j,hj⟩
      · rintro ⟨he,hall⟩
        exact ⟨⟨he,hall j₀⟩,fun j => hall j.val⟩
    obtain ⟨Q,hQstart,hQfinish,hQv,hQe⟩ :=
      graphPath_simultaneous_replacement B old new (fun i => cut.river_nontrivial i.val)
        hBV hBE
        (fun i j h => cut.rivers_edge_disjoint ha _ _ (fun he => h (Subtype.ext he)))
        (fun i => rep.start_eq i.val) (fun i => rep.finish_eq i.val)
        (fun i j h => rep.only_endpoint_intersections _ _ (fun he => h (Subtype.ext he)))
        (fun i => hRv.symm ▸ rep.avoids_retained i.val)
    rw [hRv] at hQv
    rw [hRe] at hQe
    have hne : old₀.start ≠ old₀.finish := by
      intro h
      have he := congrArg Fin.val (old₀.vertex_injective h)
      change 0 = old₀.length at he
      have hp : 0 < old₀.length := cut.river_nontrivial j₀
      omega
    have hQs : Q.start = new₀.finish := hQstart.trans (hBs.trans (rep.finish_eq j₀).symm)
    have hQf : Q.finish = new₀.start := hQfinish.trans (hBf.trans (rep.start_eq j₀).symm)
    have hne' : new₀.start ≠ new₀.finish :=
      fun h => hne ((rep.start_eq j₀).symm.trans (h.trans (rep.finish_eq j₀)))
    have positive_of_distinct (p : GraphPath G) (hne : p.start ≠ p.finish) : 0 < p.length := by
      by_contra! hn
      have h : (0 : Fin (p.length+1)) = Fin.last p.length := Fin.ext (by simp; omega)
      exact hne (congrArg p.vertex h)
    have hInter : new₀.vertexSet ∩ Q.vertexSet ⊆ {new₀.start,new₀.finish} := by
      intro v hv
      by_contra h
      have hv₀ : v ∈ new₀.vertexSet \ {new₀.start,new₀.finish} := ⟨hv.1,h⟩
      have hv' := hv.2
      rw [hQv] at hv'
      rcases hv' with hv'|hv'
      · exact disjoint_left.mp (rep.avoids_retained j₀) hv₀ hv'
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hv'
        exact disjoint_left.mp (rep.only_endpoint_intersections j₀ i.val (Ne.symm i.property)) hv₀ hi
    have hEdges : Disjoint new₀.edgeSet Q.edgeSet := by
      refine disjoint_left.mpr fun e he heQ => ?_
      rw [hQe] at heQ
      rcases heQ with heQ|heQ
      · exact disjoint_left.mp (rep.edges_avoid_retained j₀) he heQ
      · obtain ⟨i,hi⟩ := mem_iUnion.mp heQ
        exact disjoint_left.mp (rep.edges_disjoint j₀ i.val (Ne.symm i.property)) he hi
    obtain ⟨S₁,hV,hE⟩ := graphCycle_of_two_paths new₀ Q (positive_of_distinct new₀ hne')
      (positive_of_distinct Q (fun h => hne' (hQf.symm.trans (h.symm.trans hQs))))
      hne' hQs hQf hInter hEdges
    refine ⟨S₁,?_,?_⟩
    · rw [hV,hQv]
      ext v
      constructor
      · rintro (h|h|h)
        · exact Or.inr (mem_iUnion.mpr ⟨j₀,h⟩)
        · exact Or.inl h
        · obtain ⟨i,hi⟩ := mem_iUnion.mp h
          exact Or.inr (mem_iUnion.mpr ⟨i.val,hi⟩)
      · rintro (h|h)
        · exact Or.inr (Or.inl h)
        · obtain ⟨i,hi⟩ := mem_iUnion.mp h
          by_cases h : i = j₀
          · subst i
            exact Or.inl hi
          · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩))
    · rw [hE,hQe]
      ext e
      constructor
      · rintro (h|h|h)
        · exact Or.inr (mem_iUnion.mpr ⟨j₀,h⟩)
        · exact Or.inl h
        · obtain ⟨i,hi⟩ := mem_iUnion.mp h
          exact Or.inr (mem_iUnion.mpr ⟨i.val,hi⟩)
      · rintro (h|h)
        · exact Or.inr (Or.inl h)
        · obtain ⟨i,hi⟩ := mem_iUnion.mp h
          by_cases h : i = j₀
          · subst i
            exact Or.inl hi
          · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩))
  · have hEmpty : IsEmpty (Fin cut.count) :=
      ⟨fun i => hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
    letI : IsEmpty (Fin cut.count) := hEmpty
    exact ⟨S,by simp [riverRetainedVertices],by simp [riverRetainedEdges]⟩

#print axioms positiveRiver_exists_wholeSplice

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


/-- Positive-river assembly from precisely the original cut and physical
replacement paths; no externally supplied cyclic family is required. -/
theorem positiveRiver_assemble_actual {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {T : Set G.Vertex}
    {R : RailedAnnulus A a s} {S : GraphCycle G} (ha : 22 * tau N + 36 ≤ a)
    (cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha))
    (hTretained : T ⊆ riverRetainedVertices S cut.river)
    (rep : PositiveRiverReplacements R S cut.river
      (8 * tau N + 10) (combing_route_fit N a ha)) :
    ∃ S₁ : GraphCycle G, TerminalCycle G T S₁ ∧
      riverRetainedEdges S cut.river ⊆ S₁.edgeSet ∧
      ∃ selected : Finset (Fin s), selected.card = cut.count ∧
        StraightInBand R (8 * tau N + 10) (combing_route_fit N a ha) S₁ selected := by
  obtain ⟨S₁,hV,hE⟩ := positiveRiver_exists_wholeSplice (by omega) cut rep
  refine ⟨S₁,fun _ ht => hV.symm ▸ (Or.inl (hTretained ht)),fun _ ht => hE.symm ▸ (Or.inl ht),
    rep.selected,rep.selected_card,?_⟩
  rw [StraightInBand,LocalDrawing.cycleImage,hV,hE,graphImage_union_family,← rep.trace]
  have hsub : R.toWeakRailedAnnulus.trimOpen (8 * tau N + 10) (combing_route_fit N a ha) ⊆
      R.toWeakRailedAnnulus.trimClosed (2 * tau N + 4) (combing_cut_fit N a ha) :=
    (combing_trimOpen_mono R _ _ (combing_cut_fit N a ha) (combing_route_fit N a ha)
      (by omega)).trans (combing_trimOpen_subset_trimClosed R _ (combing_cut_fit N a ha))
  ext x
  constructor
  · rintro ⟨hx | hx,hb⟩
    · exact (disjoint_left.mp cut.retained_avoids_trim hx (hsub hb)).elim
    · exact ⟨hx,hb⟩
  · rintro ⟨hx,hb⟩
    exact ⟨Or.inr hx,hb⟩

#print axioms positiveRiver_assemble_actual
end Q23.Repair
