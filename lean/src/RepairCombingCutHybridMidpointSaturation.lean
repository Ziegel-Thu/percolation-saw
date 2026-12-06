import RepairCombingCutActualShortHybridSeam
import Mathlib.Combinatorics.SimpleGraph.Matching

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

theorem PlanePolylineLabelling.edge_cover_subset_of_walk_edge {V : Type*} {H : SimpleGraph V}
    (P : PlanePolylineLabelling H) {x y u v : V} (w : H.Walk x y)
    (h : s(u,v) ∈ w.edges) : cover (P.pieces u v) ⊆ cover (P.walkPieces w) := by
  induction w with
  | nil => cases h
  | @cons a b c e W ih =>
    rw [PlanePolylineLabelling.walkPieces,cover_append]
    rcases List.mem_cons.mp h with eq|h
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact subset_union_left
      · rw [(P.reversal _ _).cover_eq]
        exact subset_union_left
    · exact (ih h).trans subset_union_right

/-- Every old edge midpoint encountered by a simple hybrid cycle has
both genuine half-edges in that cycle. There is no additional turn or
traversal choice at an artificial midpoint. -/
theorem hybrid_cycle_both_half_edges {G : FiniteMultigraph} {F : Type*}
    (inc : F → Set G.Vertex) {x : ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (w : (hybridRadialGraph inc).Walk x x) (hw : w.IsCycle) (e : G.Edge)
    (half : w.toSubgraph.Adj (Sum.inl (.inr e)) (Sum.inr (G.src e)) ∨
      w.toSubgraph.Adj (Sum.inl (.inr e)) (Sum.inr (G.dst e))) :
    w.toSubgraph.Adj (Sum.inl (.inr e)) (Sum.inr (G.src e)) ∧
      w.toSubgraph.Adj (Sum.inl (.inr e)) (Sum.inr (G.dst e)) := by
  have two := hw.isCycles_spanningCoe_toSubgraph
  rcases half with h|h
  · refine ⟨h,?_⟩
    obtain ⟨other,ne,hs⟩ := two.other_adj_of_adj
      (show w.toSubgraph.spanningCoe.Adj (Sum.inl (.inr e)) (Sum.inr (G.src e)) from h)
    have ho := w.toSubgraph.adj_sub hs
    rcases other with z|v
    · exact ho.elim
    · change G.IncidentAt e v at ho
      rcases ho with eq|eq
      · exact (ne (congrArg Sum.inr eq)).elim
      · rw [eq]
        exact hs
  · refine ⟨?_,h⟩
    obtain ⟨other,ne,hs⟩ := two.other_adj_of_adj
      (show w.toSubgraph.spanningCoe.Adj (Sum.inl (.inr e)) (Sum.inr (G.dst e)) from h)
    have ho := w.toSubgraph.adj_sub hs
    rcases other with z|v
    · exact ho.elim
    · change G.IncidentAt e v at ho
      rcases ho with eq|eq
      · rw [eq]
        exact hs
      · exact (ne (congrArg Sum.inr eq)).elim

/-- In the actual polylines, if a seam uses one half of an original edge,
it contains that entire original geometric arc. -/
theorem ActualHybridLabels.whole_old_arc_of_used_half
    {G : FiniteMultigraph} {d : LocalDrawing G} {F : Type*} {a : G.Edge → ℝ → E} {z : F → E}
    {S : ActualFaceStarSystem d.asPlaneGraph a z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E}
    (R : ActualHybridLabels d S b) {x : ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (w : (hybridRadialGraph (nativeFaceIncidence d a z)).Walk x x) (hw : w.IsCycle) (e : G.Edge)
    (half : w.toSubgraph.Adj (Sum.inl (.inr e)) (Sum.inr (G.src e)) ∨
      w.toSubgraph.Adj (Sum.inl (.inr e)) (Sum.inr (G.dst e))) :
    Graph.edgeArc b (.inl e) ⊆ cover (R.label.walkPieces w) := by
  obtain ⟨ha,hb⟩ := hybrid_cycle_both_half_edges (nativeFaceIncidence d a z) w hw e half
  have hda := w.mem_edges_toSubgraph.mp (show s(Sum.inr (G.src e),Sum.inl (.inr e)) ∈
      w.toSubgraph.edgeSet from ha.symm)
  have hdb := w.mem_edges_toSubgraph.mp (show s(Sum.inl (.inr e),Sum.inr (G.dst e)) ∈
      w.toSubgraph.edgeSet from hb)
  rw [← R.oldCarrier,← R.oldHalves,cover_append]
  exact union_subset (R.label.edge_cover_subset_of_walk_edge w hda)
    (R.label.edge_cover_subset_of_walk_edge w hdb)

end Q23.Repair
#print axioms Q23.Repair.ActualHybridLabels.whole_old_arc_of_used_half
