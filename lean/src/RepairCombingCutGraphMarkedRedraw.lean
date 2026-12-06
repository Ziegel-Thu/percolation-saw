import RepairCombingCutMatchedCycleParameter
import RepairCombingCutMarkedClosedRedraw
import RepairCombingCutUniformRedraw

open Set Metric Schoenflies unitInterval
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

private theorem plane_homeo_affine (t : ℝ) (x y : E) :
    (1-t) • eucl x + t • eucl y = eucl (x + t • (y-x)) := by
  apply Prod.ext
  · change (1-t)*x 0 + t*y 0 = x 0 + t*(y 0-x 0)
    ring
  · change (1-t)*x 1 + t*y 1 = x 1 + t*(y 1-x 1)
    ring

private theorem marked_segment_avoids {ε : ℝ} {x y m : E}
    (clear : ε ≤ dist x m) (near : dist x y < ε) (s : I) :
    x + s.val • (y-x) ≠ m := by
  intro e
  have hdist : dist x (x + s.val • (y-x)) = s.val * dist x y := by
    rw [_root_.dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg s.property.1,← dist_eq_norm,_root_.dist_comm y]
  rw [e] at hdist
  have hmul := mul_le_mul_of_nonneg_right s.property.2 (dist_nonneg (x := x) (y := y))
  rw [one_mul] at hmul
  exact (not_lt_of_ge (clear.trans (hdist.le.trans hmul))) near

/-- Matched old and new small edge pieces preserve the interior of every
named original cycle at every protected mark. The result compares the
actual Jordan boundaries, not a formal parity choice. -/
theorem graph_cycle_marked_side_eq_of_close_edge_pieces {β : Type*}
    {G : Graph E β} {old new : β → ℝ → E}
    (ho : Graph.IsDrawing G old) (hn : Graph.IsDrawing G new)
    {e : β} {u v : E} {L : List β} (P : G.IsCycleThrough e u v L)
    (D B : JordanDisk)
    (d : D.boundary = eucl '' Graph.edgesCover old (e :: L))
    (b : B.boundary = eucl '' Graph.edgesCover new (e :: L))
    (m : E) (ε : ℝ)
    (clear : ∀ x ∈ Graph.edgesCover old (e :: L), ε ≤ dist x m)
    (close : ∀ b ∈ e :: L, ∀ x ∈ Graph.edgeArc old b, ∀ y ∈ Graph.edgeArc new b, dist x y < ε) :
    eucl m ∈ D.openDisk ↔ eucl m ∈ B.openDisk := by
  obtain ⟨F,H,hF,hH,iF,iH,hSafe⟩ := paired_drawn_cycle ho hn P
    (fun x y => ε ≤ dist x m ∧ dist x y < ε)
    (fun j hj x hx y hy => ⟨clear x (Graph.mem_edgesCover hj hx),close j hj x hx y hy⟩)
  have contF : ContinuousOn (eucl ∘ F) (Icc 0 1) :=
    Q23.External.planeHomeomorph.continuous.comp_continuousOn hF.continuousOn
  have contH : ContinuousOn (eucl ∘ H) (Icc 0 1) :=
    Q23.External.planeHomeomorph.continuous.comp_continuousOn hH.continuousOn
  apply JordanDisk.marked_side_eq_of_closed_straight_redraw 1 zero_lt_one
    (eucl ∘ F) (eucl ∘ H) contF contH
    (congrArg eucl hF.closes) (congrArg eucl hH.closes)
    (fun a ha c hc eq => hF.injOn ha hc (Q23.External.planeHomeomorph.injective eq))
    (fun a ha c hc eq => hH.injOn ha hc (Q23.External.planeHomeomorph.injective eq))
    ((Set.image_image eucl F I).symm.trans (by rw [iF,d]))
    ((Set.image_image eucl H I).symm.trans (by rw [iH,b]))
    (eucl m)
  intro t ht s
  have h := hSafe t ⟨ht.1,ht.2.le⟩
  change (1-s.val) • eucl (F t) + s.val • eucl (H t) ≠ eucl m
  rw [plane_homeo_affine]
  exact fun eq => marked_segment_avoids h.1 h.2 s (Q23.External.planeHomeomorph.injective eq)

/-- One controlled polygonal graph redraw works simultaneously for all named
cycles and all marks at the prescribed clearance, once the existing drawn
edge pieces satisfy the stated diameter bound. -/
theorem graph_polygonal_redraw_preserves_marked_cycle_sides_on_small_edges {β : Type*}
    {G : Graph E β} [G.Finite] {old : β → ℝ → E} (ho : Graph.IsDrawing G old)
    (ε : ℝ) (hε : 0 < ε) (marks : Set E)
    (small : ∀ e ∈ E(G), ∀ x ∈ Graph.edgeArc old e, ∀ y ∈ Graph.edgeArc old e, dist x y ≤ ε/2)
    (clear : ∀ x ∈ Graph.pointSet G old, ∀ m ∈ marks, ε ≤ dist x m) :
    ∃ new : β → ℝ → E, Graph.IsDrawing G new ∧
      (∀ e ∈ E(G), IsPolygonal (Graph.edgeArc new e)) ∧
      ∀ ⦃e u v L⦄, G.IsCycleThrough e u v L → ∀ D B : JordanDisk,
        D.boundary = eucl '' Graph.edgesCover old (e :: L) →
        B.boundary = eucl '' Graph.edgesCover new (e :: L) →
        ∀ m ∈ marks, eucl m ∈ D.openDisk ↔ eucl m ∈ B.openDisk := by
  let K (e : β) := thickening (ε/2) (Graph.edgeArc old e)
  obtain ⟨new,hn,hK⟩ := Graph.polygonal_redrawing_in_open G old ho K
    (fun _ _ => isOpen_thickening) (fun _ _ => self_subset_thickening (half_pos hε) _)
  refine ⟨new,hn,fun e he => (hK e he).1,?_⟩
  intro e u v L P D B d b m hm
  have he (j : β) (hj : j ∈ e :: L) : j ∈ E(G) := by
    rcases List.mem_cons.mp hj with rfl|h
    · exact P.isLink.edge_mem
    · exact P.isPath.edge_mem h
  refine graph_cycle_marked_side_eq_of_close_edge_pieces ho hn P D B d b m ε
    (fun x hx => clear x (Graph.edgesCover_subset_pointSet he hx) m hm) ?_
  intro j hj x hx y hy
  obtain ⟨z,hz,hzy⟩ := mem_thickening_iff.mp ((hK j (he j hj)).2 hy)
  have h := dist_triangle x z y
  have h' := small j (he j hj) x hx z hz
  rw [_root_.dist_comm] at hzy
  linarith
end Q23.Repair
#print axioms Q23.Repair.graph_polygonal_redraw_preserves_marked_cycle_sides_on_small_edges
