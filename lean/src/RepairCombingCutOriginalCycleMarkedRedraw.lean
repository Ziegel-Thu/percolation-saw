import RepairCombingCutLiftIndexedCycles

open Set Schoenflies unitInterval
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- A single concrete finite subdivision and one polygonal redraw
preserve the marked interior of every original graph cycle. The cycle
lifting in this statement uses original edge labels; new degree-two
vertices are not original combinatorial vertices. -/
theorem exists_indexed_redraw_preserving_original_cycles {β : Type*}
    {G : Graph E β} [G.Finite] {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) (marks : Set E) (finite : marks.Finite)
    (off : Disjoint (Graph.pointSet G a) marks) :
    ∃ (n : ℕ) (hn : 0 < n) (new : IndexedSliceEdge G n → ℝ → E),
      let G' := indexedSliceGraph G n a
      let old := indexedSliceArc n a
      Graph.IsDrawing G' old ∧ Graph.pointSet G' old = Graph.pointSet G a ∧
      Graph.IsDrawing G' new ∧ (∀ e ∈ E(G'), IsPolygonal (Graph.edgeArc new e)) ∧
      ∀ ⦃e u v L⦄, G.IsCycleThrough e u v L → ∀ D : JordanDisk,
        D.boundary = eucl '' Graph.edgesCover a (e :: L) →
        ∃ (e' : IndexedSliceEdge G n) (u' v' : E) (W : List (IndexedSliceEdge G n)) (B : JordanDisk),
          e'.1.val = e ∧ G'.IsCycleThrough e' u' v' W ∧
          Graph.edgesCover old (e' :: W) = Graph.edgesCover a (e :: L) ∧
          B.boundary = eucl '' Graph.edgesCover new (e' :: W) ∧
          ∀ m ∈ marks, eucl m ∈ D.openDisk ↔ eucl m ∈ B.openDisk := by
  obtain ⟨n,hn,new,oldDraw,oldCarrier,newDraw,newPoly,side⟩ :=
    exists_indexed_subdivision_marked_redraw h marks finite off
  refine ⟨n,hn,new,oldDraw,oldCarrier,newDraw,newPoly,?_⟩
  intro e u v L P D d
  obtain ⟨e',u',v',W,label,P',oldCycle⟩ := lifted_cycle_indexed_subdivision h P hn
  let C := Graph.edgesCover new (e' :: W)
  have hc : IsJordanCurve C := newDraw.cycle_isJordanCurve P'
  have pre : eucl ⁻¹' (eucl '' C) = C :=
    Set.preimage_image_eq _ Q23.External.planeHomeomorph.injective
  obtain ⟨B,hB⟩ := Q23.External.exists_repairJordanDisk (C := eucl '' C) (pre.symm ▸ hc)
  exact ⟨e',u',v',W,B,label,P',oldCycle,hB,side P' D B (by rw [oldCycle]; exact d) hB⟩

end Q23.Repair
#print axioms Q23.Repair.exists_indexed_redraw_preserving_original_cycles
