import RepairCombingCutActualTerminalBags
import RepairCombingCutActualEmptyPacking
import RepairCombingCutOffDrawingConsumer

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

/-- The marked planar extractor on a genuine simple two-connected
drawing. The low branch uses an actual complete band packing, including
its terminal or empty cases; the high branch is an original nested family. -/
theorem actual_off_drawing_extraction_twoConnected
    (G : FiniteMultigraph) (d : LocalDrawing G) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (two : d.asPlaneGraph.IsTwoConnected)
    (r : ℕ) (hr : 4 ≤ r) (mark : Q23.Repair.Plane)
    (off : mark ∉ d.graphImage univ d.localEdges) :
    (∃ (J : Type) (_ : PartialOrder J), Nonempty (AnnularSectionBags G (18*(r+1)+1) J)) ∨
      Nonempty (AnnularMarkedNestedFamily d r mark) := by
  classical
  obtain ⟨N⟩ := d.exists_nativeNestingRedraw simple full mark off
  obtain ⟨A⟩ := exists_nativeAtomicFaces d full N.drawing N.drawn N.polygonal two
  obtain ⟨B,hole,anchor⟩ := A.exists_anchor_face _ N.markerOff
  have eq : eucl (B.z hole) = mark := by rw [anchor,Q23.External.planeHomeomorph.apply_symm_apply]
  have shared := exists_packed_hybrid_with_ambient_radius_of_reflection B N.drawn simple N.polygonal two
    hole r (by rw [eq]; exact N.reflection B simple r)
  rcases actual_packed_segments_and_terminal_face_routes B N.drawn hole r hr shared with nested | bags
  · exact Or.inr (eq ▸ nested)
  · obtain ⟨S,b,R,o,Q,W,hd,emb,dis,mid,endpoint,empty⟩ := bags
    left
    by_cases hQ : Q = ∅
    · exact actual_empty_packing_bags B N.drawn R emb hole r hr (empty hQ)
    letI : Nonempty Q := (Finset.nonempty_iff_ne_empty.mpr hQ).coe_sort
    apply complete_bags_from_nonempty_physical_packing (fun i : Q => (W i).disk)
      (eucl (R.label.point (.inl (.inl hole)))) (fun i => (W i).inside) dis
      (fun v => eucl (d.planeVertex v)) (fun e => eucl (R.label.point (.inl (.inr e))))
    · intro i ext
      obtain ⟨C,hV,hE,he,hx⟩ := actual_terminal_placed_chain B R N.drawn emb
        (W i).walk (W i).cycle (W i).disk true (W i).boundary_eq hole r hr (W i).charged
        (endpoint i true ext)
      exact ⟨C,hV,hE,hx⟩
    · intro i ext
      obtain ⟨C,hV,hE,he,hx⟩ := actual_terminal_placed_chain B R N.drawn emb
        (W i).walk (W i).cycle (W i).disk false (W i).boundary_eq hole r hr (W i).charged
        (endpoint i false ext)
      exact ⟨C,hV,hE,he⟩
    · exact mid

end Q23.Repair
#print axioms Q23.Repair.actual_off_drawing_extraction_twoConnected
