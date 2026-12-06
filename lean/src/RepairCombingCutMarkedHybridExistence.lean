import RepairCombingCutSelectedMarkedRedraw
import RepairCombingCutHybridMidpointSaturation

open Set Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace ActualFaceStarSystem
variable {β F : Type*} {G : Graph E β} {a : β → ℝ → E} {z : F → E}
variable (S : ActualFaceStarSystem G a z)

theorem old_walkVertices_eq (u : E) (L : List β) :
    S.augmentedGraph.walkVertices u (L.map Sum.inl) = G.walkVertices u L := by
  ext x
  simp only [Graph.mem_walkVertices_iff,Graph.mem_coveredVertices_iff,List.mem_map]
  constructor
  · rintro (h|⟨e,⟨d,hd,rfl⟩,w,hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨d,hd,w,hw⟩
  · rintro (h|⟨e,he,w,hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Sum.inl e,⟨e,he,rfl⟩,w,hw⟩

theorem old_path_lift {u v : E} {L : List β} (P : G.IsPath u L v) :
    S.augmentedGraph.IsPath u (L.map Sum.inl) v := by
  induction P with
  | nil hx => exact .nil (Or.inl hx)
  | @cons u v w e L h P fresh ih =>
    refine Graph.IsPath.cons (show S.augmentedGraph.IsLink (Sum.inl e) u v from h) ih ?_
    rwa [S.old_walkVertices_eq]

theorem old_cycle_lift {e : β} {u v : E} {L : List β} (P : G.IsCycleThrough e u v L) :
    S.augmentedGraph.IsCycleThrough (Sum.inl e) u v (L.map Sum.inl) := by
  refine ⟨P.isLink,S.old_path_lift P.isPath,?_⟩
  rintro h
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp h
  exact P.notMem (Sum.inl.inj eq ▸ hf)

theorem old_carrier_eq (L : List β) :
    Graph.edgesCover S.augmentedArc (L.map Sum.inl) = Graph.edgesCover a L := by
  ext x
  simp only [Graph.mem_edgesCover_iff,List.mem_map]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,hp⟩
    exact ⟨e,he,hp⟩
  · rintro ⟨e,he,hp⟩
    exact ⟨_,⟨e,he,rfl⟩,hp⟩

end ActualFaceStarSystem

/-- A single true embedded marked hybrid model of a two-connected original
graph. Its full plane drawing uses actual face spokes; redrawing those
spokes preserves all marked original cycles even if a mark is itself a
face-spoke center. -/
theorem exists_actual_marked_hybrid_model {G : FiniteMultigraph} (d : LocalDrawing G)
    (simple : SimpleFiniteGraph G) (full : d.localEdges = univ)
    {F : Type*} [Finite F] (a : G.Edge → ℝ → E) (draw : Graph.IsDrawing d.asPlaneGraph a)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (connected : d.asPlaneGraph.IsTwoConnected) (z : F → E)
    (onFaces : ∀ f, z f ∈ Graph.exterior d.asPlaneGraph a)
    (distinct : Function.Injective (fun f => Graph.face d.asPlaneGraph a (z f)))
    (marks : Set E) (finite : marks.Finite)
    (off : Disjoint (Graph.pointSet d.asPlaneGraph a) marks) :
    ∃ (S : ActualFaceStarSystem d.asPlaneGraph a z)
      (b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E)
      (R : ActualHybridLabels d S b),
      Graph.IsDrawing S.augmentedGraph b ∧ PolylineEmbedded R.label ∧
      (∀ e, Disjoint (cover (R.oldPiece e)) marks) ∧
      ∀ ⦃e u v L⦄, d.asPlaneGraph.IsCycleThrough e u v L → ∀ D : JordanDisk,
        D.boundary = eucl '' Graph.edgesCover a (e::L) →
        ∃ B : JordanDisk, B.boundary = eucl '' Graph.edgesCover b ((e::L).map Sum.inl) ∧
          ∀ m ∈ marks, eucl m ∈ D.openDisk ↔ eucl m ∈ B.openDisk := by
  obtain ⟨S⟩ := exists_actual_face_star_system draw poly connected z onFaces distinct
  let K : Set (ActualFaceStarSystem.Edge d.asPlaneGraph a z) :=
    (Sum.inl : G.Edge → ActualFaceStarSystem.Edge d.asPlaneGraph a z) '' E(d.asPlaneGraph)
  have hK : K ⊆ E(S.augmentedGraph) := by
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨u,v,h⟩ := d.asPlaneGraph.exists_isLink_of_mem_edgeSet he
    exact (show S.augmentedGraph.IsLink (Sum.inl e) u v from h).edge_mem
  letI : S.augmentedGraph.Finite := by
    refine ⟨(Graph.finite_vertexSet d.asPlaneGraph).union ?_,?_⟩
    · exact finite_range _
    · letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
      have iF (f : F) : Finite (FaceIncidenceVertex d.asPlaneGraph a (z f)) :=
        ((Graph.finite_vertexSet d.asPlaneGraph).subset (fun _ h => h.1)).to_subtype
      letI : ∀ f : F, Finite (FaceIncidenceVertex d.asPlaneGraph a (z f)) := iF
      exact Set.toFinite _
  have hOff : Disjoint (⋃ e ∈ K, Graph.edgeArc S.augmentedArc e) marks := by
    apply disjoint_left.mpr
    intro p hp hm
    obtain ⟨q,⟨e,he,rfl⟩,hp⟩ := mem_iUnion₂.mp hp
    exact disjoint_left.mp off (Graph.edgeArc_subset_pointSet he hp) hm
  obtain ⟨b,hb,pb,avoid,side⟩ := exists_selected_cycle_polygonal_redraw
    (S.augmentedGraph_isDrawing draw) K hK marks finite hOff
  obtain ⟨R⟩ := actual_hybrid_labels_exist d simple full S hb pb
  refine ⟨S,b,R,hb,R.polylineEmbedded hb full,?_,?_⟩
  · intro e
    rw [R.oldCarrier]
    apply avoid
    exact ⟨e,by change e ∈ d.localEdges; rw [full]; exact mem_univ _,rfl⟩
  · intro e u v L cyc D Dbd
    have hAll (q : ActualFaceStarSystem.Edge d.asPlaneGraph a z) (hq : q ∈ (e::L).map Sum.inl) :
        q ∈ K := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      apply mem_image_of_mem
      rcases List.mem_cons.mp hp with rfl|hp
      · exact cyc.isLink.edge_mem
      · exact cyc.isPath.edge_mem hp
    have hp := side (S.old_cycle_lift cyc) hAll D (by rw [← List.map_cons,S.old_carrier_eq]; exact Dbd)
    exact hp

end Q23.Repair
#print axioms Q23.Repair.exists_actual_marked_hybrid_model
