import RepairCombingCutReassembledMarkedSides

open Set Metric Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- Relative polygonal redrawing controls the distance between any pair
of points on one named small edge, without requiring its parametrization
or orientation to match. -/
theorem graph_polygonal_redraw_edgewise_close {β : Type*}
    {G : Graph E β} [G.Finite] {a : β → ℝ → E} (ha : Graph.IsDrawing G a)
    (ε : ℝ) (hε : 0 < ε)
    (small : ∀ e ∈ E(G), ∀ x ∈ Graph.edgeArc a e, ∀ y ∈ Graph.edgeArc a e, dist x y ≤ ε/2) :
    ∃ b, Graph.IsDrawing G b ∧ (∀ e ∈ E(G), IsPolygonal (Graph.edgeArc b e)) ∧
      ∀ e ∈ E(G), ∀ x ∈ Graph.edgeArc a e, ∀ y ∈ Graph.edgeArc b e, dist x y < ε := by
  let K (e : β) := thickening (ε/2) (Graph.edgeArc a e)
  obtain ⟨b,hb,hK⟩ := Graph.polygonal_redrawing_in_open G a ha K
    (fun _ _ => isOpen_thickening) (fun _ _ => self_subset_thickening (half_pos hε) _)
  refine ⟨b,hb,fun e he => (hK e he).1,?_⟩
  intro e he x hx y hy
  obtain ⟨z,hz,hzy⟩ := mem_thickening_iff.mp ((hK e he).2 hy)
  have hh := dist_triangle x z y
  have hs := small e he x hx z hz
  rw [_root_.dist_comm] at hzy
  linarith

/-- Marked redrawing of a full drawing only needs clearance from the old
edge labels whose cycles will be used. Marks may themselves be original
vertices, and new face spokes may end at those marks. In particular this
can redraw all of a radial augmentation while preserving marked sides of
its underlying original-graph cycles. -/
theorem exists_selected_cycle_polygonal_redraw {β : Type*}
    {G : Graph E β} [G.Finite] {a : β → ℝ → E} (ha : Graph.IsDrawing G a)
    (keep : Set β) (hk : keep ⊆ E(G)) (marks : Set E) (finite : marks.Finite)
    (off : Disjoint (⋃ e ∈ keep, Graph.edgeArc a e) marks) :
    ∃ b : β → ℝ → E, Graph.IsDrawing G b ∧
      (∀ e ∈ E(G), IsPolygonal (Graph.edgeArc b e)) ∧
      (∀ e ∈ keep, Disjoint (Graph.edgeArc b e) marks) ∧
      ∀ ⦃e u v L⦄, G.IsCycleThrough e u v L → (∀ q ∈ e::L, q ∈ keep) →
      ∀ D : JordanDisk, D.boundary = eucl '' Graph.edgesCover a (e::L) →
      ∃ B : JordanDisk, B.boundary = eucl '' Graph.edgesCover b (e::L) ∧
        ∀ m ∈ marks, eucl m ∈ D.openDisk ↔ eucl m ∈ B.openDisk := by
  have hK := (Graph.finite_edgeSet G).subset hk
  have hcompact : IsCompact (⋃ e ∈ keep, Graph.edgeArc a e) :=
    hK.isCompact_biUnion (fun e he => ha.isCompact_edgeArc (hk he))
  obtain ⟨ε,hε,clear⟩ := Schoenflies.Plane.exists_dist_pos hcompact finite.isCompact off
  have sep (e : β) (he : e ∈ keep) (x : E) (hx : x ∈ Graph.edgeArc a e) (m : E) (hm : m ∈ marks) :
      ε ≤ dist x m := clear x (mem_iUnion₂.mpr ⟨e,he,hx⟩) m hm
  obtain ⟨n,hn,small⟩ := finite_drawing_indexed_slice_small ha (ε/2) (half_pos hε)
  let G' := indexedSliceGraph G n a
  let A' := indexedSliceArc (G := G) n a
  have hs : Graph.IsDrawing G' A' := indexedSliceGraph_isDrawing ha
  obtain ⟨B',hb,hpoly,close⟩ := graph_polygonal_redraw_edgewise_close hs ε hε
    (by
      rintro q - _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
      exact (small q.1.val q.1.property q.2 s hs t ht).le)
  refine ⟨reassembledMarkedArc hn ha hb,reassembledMarkedArc_isDrawing hn ha hb,
    reassembledMarkedArc_polygonal hn ha hb hpoly,?_,?_⟩
  · intro e he
    apply disjoint_left.mpr
    intro m hm hm'
    have hArc := (reassembledMarkedArc_spec hn ha hb ⟨e,hk he⟩).2.2.1
    rw [hArc] at hm
    obtain ⟨q,hq,hm⟩ := Graph.mem_edgesCover_iff.mp hm
    have eq : q.1.val = e :=
      congrArg Subtype.val ((indexedSliceChain_mem_iff ⟨e,hk he⟩ (by omega) q).mp hq).1
    have h0 : ∃ x, x ∈ Graph.edgeArc A' q := ⟨A' q 0,0,Schoenflies.zero_mem_I,rfl⟩
    obtain ⟨x,hx⟩ := h0
    have hOld : x ∈ Graph.edgeArc a e := eq ▸ indexedSliceArc_subset q hx
    have hClose := close q (by rw [indexedSliceGraph_edgeSet]; exact mem_univ q) x hx m hm
    exact (not_lt_of_ge (sep e he x hOld m hm')) hClose
  · intro e u v L cyc whole D bd
    obtain ⟨q,x,y,W,lab,cyc',hcov⟩ := lifted_cycle_indexed_subdivision ha cyc hn
    have labels (s : β) (hs : s ∈ e::L) : s ∈ E(G) := hk (whole s hs)
    have chosen (r : IndexedSliceEdge G n) (hr : r ∈ q::W) : r.1.val ∈ keep :=
      whole _ ((indexedSlices_mem_iff_of_cover_eq ha hn (q::W) (e::L) labels hcov r).1 hr)
    have hNew := hb.cycle_isJordanCurve cyc'
    let C := Graph.edgesCover B' (q::W)
    have pre : eucl ⁻¹' (eucl '' C) = C :=
      Set.preimage_image_eq _ Q23.External.planeHomeomorph.injective
    obtain ⟨B,hB⟩ := Q23.External.exists_repairJordanDisk (C := eucl '' C) (pre.symm ▸ hNew)
    have hEq := reassembledMarkedArc_cover_eq hn ha hb (e::L) (q::W) labels hcov
    refine ⟨B,by rw [hEq]; exact hB,?_⟩
    intro m hm
    refine graph_cycle_marked_side_eq_of_close_edge_pieces hs hb cyc' D B
      (by rw [hcov]; exact bd) hB m ε ?_ ?_
    · intro x hx
      obtain ⟨q,hq,hx'⟩ := Graph.mem_edgesCover_iff.mp hx
      exact sep _ (chosen q hq) x (indexedSliceArc_subset q hx') m hm
    · intro q _ x hx y hy
      exact close q (by rw [indexedSliceGraph_edgeSet]; exact mem_univ q) x hx y hy

end Q23.Repair
#print axioms Q23.Repair.exists_selected_cycle_polygonal_redraw
