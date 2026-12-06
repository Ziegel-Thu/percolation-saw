import RepairCombingCutStarRetention
import RepairCombingCutScopeProject

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

/-- Concrete anchored leaf bags for a full two-connected plane piece.
The original hybrid support is embedded in the exact saturated star
triangulation. The new face centers are not charged to the bags. -/
theorem LocalDrawing.anchored_bags_of_short_two_root_metric
    {G : FiniteMultigraph} (d : LocalDrawing G) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (two : d.asPlaneGraph.IsTwoConnected)
    (a b anchor : G.Vertex) (hab : a ≠ b) (D : ℕ)
    (rad : ∀ x, twoRootDistance (LocalDrawing.support G) a b x ≤ D) :
    ∃ (J : Type) (o : PartialOrder J) (Y : @PlacedBandBags G univ (5*(D+1)) J o),
      anchor ∈ Y.bag Y.root.root ∧ ∀ v, {j | v ∈ Y.bag j}.Nonempty := by
  classical
  obtain ⟨p,hp,hPoly⟩ := d.asPlaneGraph.polygonal_redrawing _ (d.isDrawing_asPlaneGraph simple)
  obtain ⟨A⟩ := exists_nativeAtomicFaces d full p hp hPoly two
  obtain ⟨S,augFull,M,b',B,corner,drawn,sim,twoM,corners⟩ :=
    A.native_face_star_triangular_model hp hPoly two simple full
  let f := S.retainedHom hp augFull M full
  let P := S.droppedStarProjection hp augFull M full
  have att (x : M.G.Vertex) (hx : x ∉ range f) : ∃ u, M.adjacency.Adj x (f u) := by
    apply S.attached_to_retained hp augFull M _ x hx
    intro j
    obtain ⟨e,u,v,L,C⟩ := Graph.face_cycles' hp hPoly two (A.z j) (A.actual j).1
    have ne : u ≠ v := hp.ne_of_isLink C.isCycle.isLink
    obtain ⟨i,k,h⟩ := face_incidence_two_tips hp C ne
    exact ⟨i⟩
  have hConn := d.support_connected simple two.connected
  have gConn := connected_of_adjacent_to_range f hConn att
  have hRad := radius_of_adjacent_to_range f hConn a b D rad att
  have hne : f a ≠ f b := fun h => hab (S.retainedVertex_injective hp augFull M h)
  have inc (v : M.G.Vertex) : ∃ e, M.G.IncidentAt e v := by
    have other : ∃ u : M.G.Vertex, v ≠ u := by
      by_cases hv : v = f a
      · exact ⟨f b,fun h => hne (hv.symm.trans h)⟩
      · exact ⟨f a,hv⟩
    obtain ⟨u,hu⟩ := other
    obtain ⟨w⟩ := gConn.preconnected v u
    cases w with
    | nil => exact (hu rfl).elim
    | cons edge rest =>
      obtain ⟨e,h|h⟩ := edge.2
      · exact ⟨e,Or.inl h.1⟩
      · exact ⟨e,Or.inr h.2⟩
  have hChain (x : M.G.Vertex) :
      (P.project (twoRootChain gConn (f a) (f b) x)).card ≤ D+1 := by
    have h := retained_twoRootChain_bound f hConn gConn a b D rad att
      (fun x => x ∈ range f) (fun _ h => h) x
    exact (P.project_card_le_filter _ _ (S.droppedStarProjection_owned_old hp augFull M full)).trans h
  have hEmpty : (P.project ∅).card ≤ 0 := by
    exact P.project_card_le ∅
  have hNo : ∀ ⦃v w⦄, w ∈ (∅ : Finset M.G.Vertex) →
      v ∈ twoRootChain gConn (f a) (f b) w → v ∈ (∅ : Finset M.G.Vertex) := by
    intro _ _ h _
    exact (Finset.notMem_empty _ h).elim
  obtain ⟨J,o,Y,hA,_,hV⟩ := B.triangular_native_projected_anchored_bags drawn sim
    M.adjacency gConn (fun {_ _} h => h.2) inc (f a) (f b) hne (D+1) 0 hRad
    ∅ (by simp) hNo corner corners P (D+1) 0 (5*(D+1)) (by omega)
    hChain hEmpty (f anchor)
  exact ⟨J,o,Y,hA anchor (P.owns_center anchor),hV⟩

end Q23.Repair
#print axioms Q23.Repair.LocalDrawing.anchored_bags_of_short_two_root_metric
