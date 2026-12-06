import RepairCombingCutStarIncidences
import RepairCombingCutNativeFaceBoundary

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

namespace ActualFaceStarSystem
variable {β F : Type*} {G : Graph E β} {a : β → ℝ → E} {z : F → E}
variable (S : ActualFaceStarSystem G a z)

theorem augmented_vertex_card [G.Finite] [Finite F] :
    V(S.augmentedGraph).ncard = V(G).ncard + Nat.card F := by
  have dis : Disjoint V(G) (range S.faceCenter) :=
    disjoint_left.mpr (by rintro _ h ⟨f,rfl⟩; exact S.center_not_old f h)
  change (V(G) ∪ range S.faceCenter).ncard = _
  rw [Set.ncard_union_eq dis (Graph.finite_vertexSet (G := G)) (Set.finite_range _),
    ← Set.image_univ,Set.ncard_image_of_injective _ S.center_inj,Set.ncard_univ]

theorem augmented_full_edges (full : ∀ e : β, e ∈ E(G)) : E(S.augmentedGraph) = univ := by
  apply Set.eq_univ_of_forall
  rintro (e|⟨f,i⟩)
  · obtain ⟨x,y,h⟩ := G.exists_isLink_of_mem_edgeSet (full e)
    exact (S.augmented_old_link h).edge_mem
  · exact (S.augmented_spoke f i).edge_mem

end ActualFaceStarSystem

theorem LocalDrawing.asPlaneGraph_vertex_card {G : FiniteMultigraph} (d : LocalDrawing G) :
    V(d.asPlaneGraph).ncard = G.vertexCount := by
  letI : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
  change (range d.planeVertex).ncard = _
  rw [← Set.image_univ,Set.ncard_image_of_injective _ d.planeVertex_injective,Set.ncard_univ]
  exact Nat.card_fin _

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
variable (A : NativeAtomicFaces d a)
local notation "F" => OverlayFace A.routes.full
local instance : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))

/-- Saturation of the actual face-star graph follows from counting its
true face-boundary incidences, not from assuming its faces are triangles. -/
theorem saturation_of_actual_native_face_stars
    (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (T : SimpleGraph G.Vertex) (htree : T.IsTree)
    (covered : ∀ ⦃x y : G.Vertex⦄, T.Adj x y → ∃ e, G.Incident e x y)
    (S : ActualFaceStarSystem d.asPlaneGraph a A.z) :
    E(S.augmentedGraph).ncard + 6 = 3 * V(S.augmentedGraph).ncard := by
  classical
  letI : Finite F := A.finiteFaces
  letI : Fintype F := Fintype.ofFinite F
  letI (f : F) : Finite (FaceIncidenceVertex d.asPlaneGraph a (A.z f)) :=
    ((Graph.finite_vertexSet (G := d.asPlaneGraph)).subset (fun _ h => h.1)).to_subtype
  letI (f : F) : Fintype (FaceIncidenceVertex d.asPlaneGraph a (A.z f)) :=
    Fintype.ofFinite _
  obtain ⟨L,hL,hSum⟩ := A.native_faceCycle_incidence_sum drawn poly two
  have one (f : F) : Fintype.card (FaceIncidenceVertex d.asPlaneGraph a (A.z f)) =
      (L f).length := by
    obtain ⟨e,x,y,P,C,h⟩ := hL f
    rw [h,← Nat.card_eq_fintype_card]
    exact face_incidence_card_of_cycle drawn C
  have ev := A.native_euler_eq_of_spanning_tree drawn simple T htree covered
  have hV := S.augmented_vertex_card
  rw [d.asPlaneGraph_vertex_card] at hV
  have hE := S.augmented_full_edges (fun e => by change e ∈ d.localEdges; rw [full]; trivial)
  rw [hE,Set.ncard_univ,Nat.card_eq_fintype_card]
  change Fintype.card (G.Edge ⊕ (Σ f : F, FaceIncidenceVertex d.asPlaneGraph a (A.z f))) + 6 = _
  rw [Fintype.card_sum,Fintype.card_sigma,Finset.sum_congr rfl (fun f _ => one f),hSum,hV]
  change Fintype.card (Fin G.edgeCount) + 2 * Fintype.card (Fin G.edgeCount) + 6 = _
  simp only [Fintype.card_fin]
  omega

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.ActualFaceStarSystem.augmented_vertex_card
#print axioms Q23.Repair.ActualFaceStarSystem.augmented_full_edges
#print axioms Q23.Repair.NativeAtomicFaces.saturation_of_actual_native_face_stars
