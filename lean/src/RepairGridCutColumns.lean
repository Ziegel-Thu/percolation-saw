import RepairGridCutData
import RepairGridCutColumnPaths
import RepairGridCutIntersection
import RepairGridCutSubcycle
import RepairGridCutPartition

namespace Q23.Repair

/-- A true positive path contained in the single cycle, with no other marked
endpoint internally, must be exactly one of its six actual cut arcs. This
node must be proved from physical edge identities, including parallel 2-cycles. -/
theorem grid43_column_path_is_cut_arc {G : FiniteMultigraph}
    (S : GraphCycle G) (M : Grid43Subdivision G)
    (O : GridSixOrder S M) (A : SixCutArcs S O.order)
    (c : Fin 3) (p : GraphPath G)
    (hpos : 0 < p.length) (hedges : p.edgeSet ⊆ S.edgeSet)
    (hstart : p.start = M.endpoint (c, false))
    (hfinish : p.finish = M.endpoint (c, true))
    (hmarkers : ∀ i : Fin 6, M.endpoint (O.label i) ∈ p.vertexSet →
      O.label i = (c, false) ∨ O.label i = (c, true)) :
    ∃ i : Fin 6,
      (A.path i).vertexSet = p.vertexSet ∧ (A.path i).edgeSet = p.edgeSet ∧
      ((O.label i = (c, false) ∧ O.label (sixCutNext i) = (c, true)) ∨
       (O.label i = (c, true) ∧ O.label (sixCutNext i) = (c, false))) := by
  classical
  let a := O.label.symm (c, false)
  let b := O.label.symm (c, true)
  have ha : O.label a = (c, false) := O.label.apply_symm_apply _
  have hb : O.label b = (c, true) := O.label.apply_symm_apply _
  have hab : a ≠ b := by
    intro heq
    have hh := congrArg O.label heq
    rw [ha, hb] at hh
    exact Bool.false_ne_true (congrArg Prod.snd hh)
  have hpa : p.start = S.vertex (O.order.position a) := by
    rw [O.at_marker a, ha]
    exact hstart
  have hpb : p.finish = S.vertex (O.order.position b) := by
    rw [O.at_marker b, hb]
    exact hfinish
  have noInternal (x y : Fin 6)
      (hv : p.vertexSet = cycleForwardVertices S (O.order.position x) (O.order.position y))
      (hxy : (O.label x = (c, false) ∧ O.label y = (c, true)) ∨
        (O.label x = (c, true) ∧ O.label y = (c, false))) :
      ∀ i : Fin 6, S.vertex (O.order.position i) ∈
        cycleForwardVertices S (O.order.position x) (O.order.position y) → i = x ∨ i = y := by
    intro i hi
    have himem : M.endpoint (O.label i) ∈ p.vertexSet := by
      rw [hv, ← O.at_marker i]
      exact hi
    have hilabel := hmarkers i himem
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases hilabel with hi | hi
      · exact Or.inl (O.label.injective (hi.trans hx.symm))
      · exact Or.inr (O.label.injective (hi.trans hy.symm))
    · rcases hilabel with hi | hi
      · exact Or.inr (O.label.injective (hi.trans hy.symm))
      · exact Or.inl (O.label.injective (hi.trans hx.symm))
  have hposne : O.order.position a ≠ O.order.position b :=
    fun h => hab (O.order.increasing.injective h)
  obtain h | h := graphPath_subcycle_is_forward_or_reverse_arc S p
    (O.order.position a) (O.order.position b) hposne hpos hedges hpa hpb
  · have hnext := sixCut_no_internal_marker_next S O.order a b hab
      (noInternal a b h.1 (Or.inl ⟨ha, hb⟩))
    refine ⟨a, ?_, ?_, Or.inl ⟨ha, ?_⟩⟩
    · rw [A.vertex_exact, ← hnext]
      exact h.1.symm
    · rw [A.edge_exact, ← hnext]
      exact h.2.symm
    · rw [← hnext]
      exact hb
  · have hnext := sixCut_no_internal_marker_next S O.order b a hab.symm
      (noInternal b a h.1 (Or.inr ⟨hb, ha⟩))
    refine ⟨b, ?_, ?_, Or.inr ⟨hb, ?_⟩⟩
    · rw [A.vertex_exact, ← hnext]
      exact h.1.symm
    · rw [A.edge_exact, ← hnext]
      exact h.2.symm
    · rw [← hnext]
      exact ha

/-- Core structural leaf: degree-two continuation along each subdivided column
identifies three entire column arcs; the three remaining arcs have no grid
vertices except their endpoints and no grid edges. Must be proved from hV/hE. -/
theorem grid43_cut_arc_classification {G : FiniteMultigraph} (S : GraphCycle G)
    (M : Grid43Subdivision G)
    (hVertices : S.vertexSet ∩ M.vertices = M.columnVertices)
    (hEdges : S.edgeSet ∩ M.edges = M.columnEdges)
    (O : GridSixOrder S M) (A : SixCutArcs S O.order) :
    Nonempty (GridArcPartition S M O A) := by
  classical
  obtain ⟨_hEnds, X, hX, _hDisjoint, hMarkers⟩ := grid43_complete_columns M
  have hslots : ∀ c : Fin 3, ∃ j : Fin 6,
      (A.path j).vertexSet = oneColumnVertices M c ∧
      (A.path j).edgeSet = oneColumnEdges M c ∧
      ((O.label j = (c, false) ∧ O.label (sixCutNext j) = (c, true)) ∨
       (O.label j = (c, true) ∧ O.label (sixCutNext j) = (c, false))) := by
    intro c
    obtain ⟨hp, hs, ht, hv, he⟩ := hX c
    have hsubset : (X c).edgeSet ⊆ S.edgeSet := by
      intro e hmem
      rw [he] at hmem
      obtain ⟨r, hr⟩ := hmem
      have hh : e ∈ S.edgeSet ∩ M.edges := by
        rw [hEdges]
        exact ⟨r, c, hr⟩
      exact hh.1
    obtain ⟨j, hjv, hje, hjends⟩ :=
      grid43_column_path_is_cut_arc S M O A c (X c) hp hsubset hs ht
        (fun i hi => hMarkers c (O.label i) hi)
    exact ⟨j, hjv.trans hv, hje.trans he, hjends⟩
  choose slot hslot using hslots
  exact grid43_arc_partition_of_columns S M hVertices hEdges O A slot hslot


end Q23.Repair
#print axioms Q23.Repair.grid43_cut_arc_classification
