import RepairCombingCutUniformSubdivisionDrawing
import RepairCombingCutGraphMarkedRedraw

open Set Metric Schoenflies unitInterval
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

instance indexedSliceGraph_finite {β : Type*} (G : Graph E β) [G.Finite] (n : ℕ)
    (a : β → ℝ → E) : (indexedSliceGraph G n a).Finite where
  finite_vertexSet := (Graph.finite_vertexSet G).union ((finite_range _).union (finite_range _))
  finite_edgeSet := by rw [indexedSliceGraph_edgeSet]; exact Set.toFinite _

theorem indexedSliceArc_adjacent {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    {n : ℕ} (e : ↑E(G)) (i j : Fin n) (h : i.val+1 = j.val) :
    indexedSliceArc n a (e,i) 1 = indexedSliceArc n a (e,j) 0 := by
  unfold indexedSliceArc indexedSplitTime
  have he : (i.val:ℝ)+1 = j.val := by exact_mod_cast h
  rw [he,add_zero]

theorem indexedSliceArc_first {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    {n : ℕ} (e : ↑E(G)) (i : Fin n) (h : i.val = 0) :
    indexedSliceArc n a (e,i) 0 = a e.val 0 := by
  simp [indexedSliceArc,indexedSplitTime,h]

theorem indexedSliceArc_last {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    {n : ℕ} (e : ↑E(G)) (i : Fin n) (h : i.val+1 = n) :
    indexedSliceArc n a (e,i) 1 = a e.val 1 := by
  have hn : (n:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have he : (i.val:ℝ)+1 = n := by exact_mod_cast h
  unfold indexedSliceArc indexedSplitTime
  rw [he,div_self hn]

theorem indexedSliceArc_iUnion {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    {n : ℕ} (hn : 0 < n) (e : ↑E(G)) :
    (⋃ j : Fin n, Graph.edgeArc (indexedSliceArc n a) (e,j)) = Graph.edgeArc a e.val := by
  ext p
  constructor
  · intro hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact indexedSliceArc_subset (e,j) hj
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨j,s,hs,h⟩ := indexedSplitTime_surj_onto hn ht
    exact mem_iUnion.mpr ⟨j,s,hs,congrArg (a e.val) h⟩

/-- An arbitrary finite continuous drawing has an actual finite indexed
subdivision of exactly the same carrier; after redrawing that graph all
its named cycles retain all their protected marked Jordan sides. -/
theorem exists_indexed_subdivision_marked_redraw {β : Type*} {G : Graph E β} [G.Finite]
    {a : β → ℝ → E} (h : Graph.IsDrawing G a) (marks : Set E)
    (finite : marks.Finite) (off : Disjoint (Graph.pointSet G a) marks) :
    ∃ (n : ℕ) (hn : 0 < n) (new : IndexedSliceEdge G n → ℝ → E),
      let G' := indexedSliceGraph G n a
      let old := indexedSliceArc n a
      Graph.IsDrawing G' old ∧ Graph.pointSet G' old = Graph.pointSet G a ∧
      Graph.IsDrawing G' new ∧ (∀ e ∈ E(G'), IsPolygonal (Graph.edgeArc new e)) ∧
      ∀ ⦃e u v L⦄, G'.IsCycleThrough e u v L → ∀ D B : JordanDisk,
        D.boundary = eucl '' Graph.edgesCover old (e :: L) →
        B.boundary = eucl '' Graph.edgesCover new (e :: L) →
        ∀ m ∈ marks, eucl m ∈ D.openDisk ↔ eucl m ∈ B.openDisk := by
  obtain ⟨ε,hε,clear⟩ := h.mark_clearance marks finite off
  obtain ⟨n,hn,small⟩ := finite_drawing_indexed_slice_small h (ε/2) (half_pos hε)
  have hd := indexedSliceGraph_isDrawing (n := n) h
  have hs := indexedSliceGraph_pointSet_eq (G := G) hn a
  obtain ⟨new,hn',poly,side⟩ := graph_polygonal_redraw_preserves_marked_cycle_sides_on_small_edges
    hd ε hε marks
    (by
      rintro q - _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
      exact (small q.1.val q.1.property q.2 s hs t ht).le)
    (by rw [hs]; exact clear)
  exact ⟨n,hn,new,hd,hs,hn',poly,side⟩
end Q23.Repair
#print axioms Q23.Repair.exists_indexed_subdivision_marked_redraw
