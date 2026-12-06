import RepairCombingCutNativeStarSaturation
import RepairCombingCutFiniteDrawingReindex

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

namespace LocalDrawing
variable {G : FiniteMultigraph} (d : LocalDrawing G)

theorem asPlaneGraph_noLoop (h : SimpleFiniteGraph G) :
    ∀ ⦃e : G.Edge⦄ ⦃x : E⦄, ¬ d.asPlaneGraph.IsLink e x x := by
  rintro e x ⟨_,⟨h1,h2⟩|⟨h1,h2⟩⟩
  · exact h.1 e (d.planeVertex_injective (h1.symm.trans h2))
  · exact h.1 e (d.planeVertex_injective (h2.symm.trans h1))

theorem asPlaneGraph_noParallel (h : SimpleFiniteGraph G) :
    ∀ ⦃e f : G.Edge⦄ ⦃x y : E⦄, d.asPlaneGraph.IsLink e x y →
      d.asPlaneGraph.IsLink f x y → e = f := by
  rintro e f x y ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ ⟨_,⟨he,hf⟩|⟨he,hf⟩⟩
  · exact h.2 e f (Or.inl ⟨d.planeVertex_injective he,d.planeVertex_injective hf⟩)
  · exact h.2 e f (Or.inr ⟨d.planeVertex_injective he,d.planeVertex_injective hf⟩)
  · exact h.2 e f (Or.inr ⟨d.planeVertex_injective hf,d.planeVertex_injective he⟩)
  · exact h.2 e f (Or.inl ⟨d.planeVertex_injective hf,d.planeVertex_injective he⟩)

def support (G : FiniteMultigraph) : SimpleGraph G.Vertex where
  Adj u v := ∃ e, G.Incident e u v ∧ u ≠ v
  symm := by
    constructor
    rintro u v ⟨e,(h|h),hn⟩
    · exact ⟨e,Or.inr h,hn.symm⟩
    · exact ⟨e,Or.inl h,hn.symm⟩
  loopless.irrefl _ h := h.choose_spec.2 rfl

theorem support_walk (hSimple : SimpleFiniteGraph G)
    {p q : E} {L : List G.Edge} (h : d.asPlaneGraph.IsWalk p L q) :
    ∀ x y : G.Vertex, d.planeVertex x = p → d.planeVertex y = q →
      (support G).Reachable x y := by
  induction h with
  | nil hp =>
    intro x y hx hy
    obtain rfl := d.planeVertex_injective (hx.trans hy.symm)
    exact ⟨.nil⟩
  | @cons p w q e P he hp ih =>
    intro x y hx hy
    obtain ⟨v,hv⟩ := he.right_mem
    obtain ⟨W⟩ := ih v y hv hy
    rw [← hx,← hv] at he
    have ne : x ≠ v := by
      intro h; subst v
      exact d.asPlaneGraph_noLoop hSimple he
    have inc : G.Incident e x v := by
      rcases he.2 with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inl ⟨d.planeVertex_injective h1.symm,d.planeVertex_injective h2.symm⟩
      · exact Or.inr ⟨d.planeVertex_injective h2.symm,d.planeVertex_injective h1.symm⟩
    exact ⟨.cons ⟨e,inc,ne⟩ W⟩

theorem support_connected (hSimple : SimpleFiniteGraph G) (c : d.asPlaneGraph.Connected) :
    (support G).Connected := by
  obtain ⟨w,hw⟩ := c.nonempty
  obtain ⟨v,rfl⟩ := hw
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨v,fun u => ?_⟩
  obtain ⟨W,hW⟩ := c.reaches (Set.mem_range_self v) (Set.mem_range_self u)
  exact d.support_walk hSimple hW v u rfl rfl

end LocalDrawing

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
variable (A : NativeAtomicFaces d a)
local notation "F" => OverlayFace A.routes.full

/-- Obtain a simple count-saturated triangulation by augmenting an
actual simple two-connected drawing. The finite result keeps the full
incidence labels of the original starred graph. -/
theorem native_face_star_saturated_model
    (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (T : SimpleGraph G.Vertex) (htree : T.IsTree)
    (covered : ∀ ⦃x y : G.Vertex⦄, T.Adj x y → ∃ e, G.Incident e x y) :
    ∃ (S : ActualFaceStarSystem d.asPlaneGraph a A.z)
      (augFull : E(S.augmentedGraph) = univ)
      (M : (ArcGraphSystem.ofFullDrawing (S.augmentedGraph_isDrawing drawn) augFull).FiniteModel),
      SimpleFiniteGraph M.G ∧ M.localDraw.asPlaneGraph.IsTwoConnected ∧
      M.G.edgeCount + 6 = 3 * M.G.vertexCount := by
  classical
  letI : Finite F := A.finiteFaces
  letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  letI (f : F) : Finite (FaceIncidenceVertex d.asPlaneGraph a (A.z f)) :=
    ((Graph.finite_vertexSet (G := d.asPlaneGraph)).subset (fun _ h => h.1)).to_subtype
  have off (f : F) : A.z f ∈ Graph.exterior d.asPlaneGraph a := (A.actual f).1
  have inj : Function.Injective (fun f => Graph.face d.asPlaneGraph a (A.z f)) := by
    intro f g e
    exact Subtype.ext ((A.actual f).2.trans (e.trans (A.actual g).2.symm))
  obtain ⟨S⟩ := exists_actual_face_star_system drawn poly two A.z off inj
  let J := S.augmentedGraph
  have augFull : E(J) = univ :=
    S.augmented_full_edges (fun e => by change e ∈ d.localEdges; rw [full]; trivial)
  have oldFinite : V(d.asPlaneGraph).Finite := Graph.finite_vertexSet (G := d.asPlaneGraph)
  letI : Finite V(J) := (oldFinite.union (Set.finite_range S.faceCenter)).to_subtype
  let R := ArcGraphSystem.ofFullDrawing (S.augmentedGraph_isDrawing drawn) augFull
  let M := R.finiteModel
  have eqR : R.graph = J := by
    apply Graph.ext
    · change Set.range (Subtype.val : V(J) → E) = V(J)
      exact Subtype.range_coe
    · exact ArcGraphSystem.ofFullDrawing_link_iff _ _
  have Jtwo : J.IsTwoConnected := by
    apply S.augmented_twoConnected two
    intro f
    obtain ⟨e,x,y,L,C⟩ := Graph.face_cycles' drawn poly two (A.z f) (off f)
    apply face_incidence_two_tips drawn C
    intro h; subst y
    exact d.asPlaneGraph_noLoop simple C.isCycle.isLink
  have simpG := S.augmented_simple (d.asPlaneGraph_noLoop simple) (d.asPlaneGraph_noParallel simple)
  refine ⟨S,augFull,M,?_,M.planeGraph_twoConnected (eqR.symm ▸ Jtwo),?_⟩
  · apply M.is_simple
    · intro e h
      have he := R.isLink e
      rw [h,eqR] at he
      exact simpG.1 he
    · intro e f h
      have he := R.isLink e
      have hf := R.isLink f
      rw [eqR] at he hf
      rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2] at he
        exact simpG.2 he hf
      · rw [h1,h2] at he
        exact simpG.2 he.symm hf
  · rw [M.card_edges,M.card_vertices,Nat.card_coe_set_eq,← Set.ncard_univ,← augFull]
    exact A.saturation_of_actual_native_face_stars drawn poly two simple full T htree covered S

/-- Redraw the saturated augmentation on its same labelled physical
vertices and obtain exact triangular face corners. -/
theorem native_face_star_triangular_model
    (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) :
    ∃ (S : ActualFaceStarSystem d.asPlaneGraph a A.z)
      (augFull : E(S.augmentedGraph) = univ)
      (M : (ArcGraphSystem.ofFullDrawing (S.augmentedGraph_isDrawing drawn) augFull).FiniteModel)
      (newArc : M.G.Edge → ℝ → E) (B : NativeAtomicFaces M.localDraw newArc)
      (corner : OverlayFace B.routes.full → Fin 3 → M.G.Vertex),
      Graph.IsDrawing M.localDraw.asPlaneGraph newArc ∧ SimpleFiniteGraph M.G ∧
      M.localDraw.asPlaneGraph.IsTwoConnected ∧
      ∀ f v, (∃ i, corner f i = v) ↔ M.localDraw.planeVertex v ∈ closure f.val := by
  classical
  have c := d.support_connected simple two.connected
  obtain ⟨T,hT,tr⟩ := c.exists_isTree_le
  obtain ⟨S,augFull,M,sim,twoM,sat⟩ := A.native_face_star_saturated_model drawn poly two simple full
    T tr (fun {_ _} h => ⟨(hT h).choose,(hT h).choose_spec.1⟩)
  obtain ⟨b,hDraw,hPoly⟩ := M.localDraw.asPlaneGraph.polygonal_redrawing _ (M.localDraw.isDrawing_asPlaneGraph sim)
  obtain ⟨B⟩ := exists_nativeAtomicFaces M.localDraw M.full b hDraw hPoly twoM
  letI : Finite (OverlayFace B.routes.full) := B.finiteFaces
  letI : Fintype (OverlayFace B.routes.full) := Fintype.ofFinite _
  letI : Fintype M.G.Edge := inferInstanceAs (Fintype (Fin M.G.edgeCount))
  obtain ⟨T',hT',tr'⟩ := (M.localDraw.support_connected sim twoM.connected).exists_isTree_le
  have euler := B.native_euler_eq_of_spanning_tree hDraw sim T' tr'
    (fun {_ _} h => ⟨(hT' h).choose,(hT' h).choose_spec.1⟩)
  have tight : 2*Fintype.card M.G.Edge = 3*Fintype.card (OverlayFace B.routes.full) := by
    rw [Nat.card_eq_fintype_card] at euler
    rw [show Fintype.card M.G.Edge = M.G.edgeCount from Fintype.card_fin _]
    omega
  obtain ⟨corner,hCorner⟩ := B.exists_exact_native_triangular_corners sim hDraw hPoly twoM tight
  exact ⟨S,augFull,M,b,B,corner,hDraw,sim,twoM,hCorner⟩

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.native_face_star_saturated_model

#print axioms Q23.Repair.NativeAtomicFaces.native_face_star_triangular_model
