import RepairCombingCutRedrawMarkedAvoidance

open Set Metric unitInterval Schoenflies
open scoped Graph
namespace Graph

/-- Once arcs have been subdivided into small pieces, relative redrawing
gives uniform parametrized control on each exact named piece. The
parametrizations need not be matched by any further reordering. -/
theorem polygonal_redrawing_uniform_on_small_edges {β : Type*}
    (G : Graph Plane β) [G.Finite] (old : β → ℝ → Plane)
    (h : IsDrawing G old) (ε : ℝ) (hε : 0 < ε)
    (small : ∀ e ∈ E(G), ∀ a ∈ edgeArc old e, ∀ b ∈ edgeArc old e, dist a b ≤ ε/2) :
    ∃ new : β → ℝ → Plane, IsDrawing G new ∧
      (∀ e ∈ E(G), IsPolygonal (edgeArc new e)) ∧
      ∀ e ∈ E(G), ∀ t ∈ I, dist (old e t) (new e t) < ε := by
  let K (e : β) := thickening (ε/2) (edgeArc old e)
  have hOpen (e : β) (_ : e ∈ E(G)) : IsOpen (K e) := isOpen_thickening
  have hS (e : β) (_ : e ∈ E(G)) : edgeArc old e ⊆ K e :=
    self_subset_thickening (half_pos hε) _
  obtain ⟨new,hd,hn⟩ := polygonal_redrawing_in_open G old h K hOpen hS
  refine ⟨new,hd,fun e he => (hn e he).1,?_⟩
  intro e he t ht
  have hn' : new e t ∈ K e := (hn e he).2 ⟨t,ht,rfl⟩
  obtain ⟨p,hp,hdist⟩ := mem_thickening_iff.mp hn'
  have ho' : old e t ∈ edgeArc old e := ⟨t,ht,rfl⟩
  have hh := dist_triangle (old e t) p (new e t)
  have h' := small e he _ ho' _ hp
  rw [_root_.dist_comm] at hdist
  linarith

/-- Finite protected marks retain a positive margin from the complete
original drawing. This is the clearance used for a mark-avoiding
homotopy after actual subdivision; it is not an assertion of side
preservation for arbitrary redrawings. -/
theorem IsDrawing.mark_clearance {β : Type*} {G : Graph Plane β} [G.Finite]
    {old : β → ℝ → Plane} (h : IsDrawing G old)
    (marks : Set Plane) (hf : marks.Finite) (hm : Disjoint (pointSet G old) marks) :
    ∃ ε > 0, ∀ z ∈ pointSet G old, ∀ m ∈ marks, ε ≤ dist z m :=
  Schoenflies.Plane.exists_dist_pos h.isCompact_pointSet hf.isCompact hm

end Graph
#print axioms Graph.polygonal_redrawing_uniform_on_small_edges
