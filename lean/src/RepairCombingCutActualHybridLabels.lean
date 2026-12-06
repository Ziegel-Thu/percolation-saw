import RepairCombingCutCleanHybridHalves
import RepairCombingCutRadialAugmentation
import RepairCombingCutPlaneGraph

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

/-- Genuine incidence of an old vertex with a native face boundary. -/
def nativeFaceIncidence {G : FiniteMultigraph} (d : LocalDrawing G) {F : Type*}
    (a : G.Edge → ℝ → E) (z : F → E) (f : F) : Set G.Vertex :=
  {v | d.planeVertex v ∈ frontier (Graph.face d.asPlaneGraph a (z f))}

/-- A hybrid labelling realized by the actual original arcs and face
spokes of a single polygonal plane graph. Its two halves have the exact
old carrier and mod-two ray labels. -/
structure ActualHybridLabels {G : FiniteMultigraph} (d : LocalDrawing G) {F : Type*}
    {a : G.Edge → ℝ → E} {z : F → E} (S : ActualFaceStarSystem d.asPlaneGraph a z)
    (b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E) where
  label : PlanePolylineLabelling (hybridRadialGraph (nativeFaceIncidence d a z))
  oldPiece : G.Edge → List Piece
  oldVertex : ∀ v, label.point (Sum.inr v) = d.planeVertex v
  facePoint : ∀ f, label.point (Sum.inl (.inl f)) = z f
  spoke : ∀ f v (h : v ∈ nativeFaceIncidence d a z f),
    cover (label.pieces (Sum.inl (.inl f)) (Sum.inr v)) =
      Graph.edgeArc b (.inr ⟨f,⟨d.planeVertex v,⟨mem_range_self v,h⟩⟩⟩)
  oldCarrier : ∀ e, cover (oldPiece e) = Graph.edgeArc b (.inl e)
  oldHalves : ∀ e,
    cover (label.pieces (Sum.inr (G.src e)) (Sum.inl (.inr e)) ++
      label.pieces (Sum.inl (.inr e)) (Sum.inr (G.dst e))) = cover (oldPiece e)
  halfIntersection : ∀ e,
    cover (label.pieces (Sum.inr (G.src e)) (Sum.inl (.inr e))) ∩
      cover (label.pieces (Sum.inl (.inr e)) (Sum.inr (G.dst e))) =
        {label.point (Sum.inl (.inr e))}
  actualArc : ∀ ⦃x y⦄, (hybridRadialGraph (nativeFaceIncidence d a z)).Adj x y →
    IsArcBetween (cover (label.pieces x y)) (label.point x) (label.point y)
  pieces_nondeg : ∀ ⦃x y⦄, (hybridRadialGraph (nativeFaceIncidence d a z)).Adj x y →
    ∀ p ∈ label.pieces x y, p.Nondeg
  points_injective : Function.Injective label.point
  midpoint_not_old_vertex : ∀ e, label.point (Sum.inl (.inr e)) ∉ V(S.augmentedGraph)
  oldTags : ∀ e dir p q,
    label.label dir p q (Sum.inr (G.src e)) (Sum.inl (.inr e)) +
      label.label dir p q (Sum.inl (.inr e)) (Sum.inr (G.dst e)) =
        parity dir (oldPiece e) p + parity dir (oldPiece e) q
  oldClean : ∀ e, CleanAtomicOverlay (oldPiece e)
  oldOpen : ∀ e p, p ∈ oldPiece e →
    d.planeVertex (G.src e) ∉ openSegment ℝ p.1 p.2 ∧
    d.planeVertex (G.dst e) ∉ openSegment ℝ p.1 p.2
  oldChain : ∀ e, IsChainFrom (oldPiece e) (d.planeVertex (G.src e)) (d.planeVertex (G.dst e))
  oldConcat : ∀ e, label.pieces (Sum.inr (G.src e)) (Sum.inl (.inr e)) ++
      label.pieces (Sum.inl (.inr e)) (Sum.inr (G.dst e)) = oldPiece e

/-- Construct all canonical hybrid direction labels at once from an
actual polygonal redraw of the whole augmented graph. Old lifted edges
use a true cut of their own polyline; the face links are precisely the
drawn spokes and not straight-line substitutes. -/
theorem actual_hybrid_labels_exist {G : FiniteMultigraph} (d : LocalDrawing G)
    (simple : SimpleFiniteGraph G) (full : d.localEdges = univ)
    {F : Type*} {a : G.Edge → ℝ → E} {z : F → E}
    (S : ActualFaceStarSystem d.asPlaneGraph a z)
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E}
    (hb : Graph.IsDrawing S.augmentedGraph b)
    (poly : ∀ e ∈ E(S.augmentedGraph), IsPolygonal (Graph.edgeArc b e)) :
    Nonempty (ActualHybridLabels d S b) := by
  classical
  let I := nativeFaceIncidence d a z
  have oldLink (e : G.Edge) : S.augmentedGraph.IsLink (.inl e)
      (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) := by
    exact ⟨by rw [full]; exact mem_univ _,Or.inl ⟨rfl,rfl⟩⟩
  have neq (e : G.Edge) : d.planeVertex (G.src e) ≠ d.planeVertex (G.dst e) :=
    fun h => simple.1 e (d.planeVertex_injective h)
  have oldData (e : G.Edge) := polygonal_arc_has_clean_true_halves
    (hb.edge_isArcBetween (oldLink e)) (poly _ (oldLink e).edge_mem)
  choose cut L R cutSrc cutDst lDir rDir lArc rArc halves joinCov oldClean oldOpen using oldData
  let old (e : G.Edge) := L e ++ R e
  have midArc (e : G.Edge) : cut e ∈ Graph.edgeArc b (.inl e) := by
    rw [← joinCov e,cover_append]
    exact Or.inl (lArc e).right_mem
  have midNot (e : G.Edge) : cut e ∉ V(S.augmentedGraph) := by
    intro h
    exact (hb.vertex_mem_edgeArc (oldLink e) h (midArc e)).elim (cutSrc e) (cutDst e)
  have midDistinct : Function.Injective cut := by
    intro e f eq
    by_contra h
    have neq : (.inl e : ActualFaceStarSystem.Edge d.asPlaneGraph a z) ≠ .inl f :=
      fun e => h (Sum.inl.inj e)
    exact midNot e (hb.edge_inter (oldLink e).edge_mem (oldLink f).edge_mem neq
      (midArc e) (eq.symm ▸ midArc f)).1
  let q (f : F) (v : G.Vertex) (hv : v ∈ I f) :
      ActualFaceStarSystem.Edge d.asPlaneGraph a z :=
    .inr ⟨f,⟨d.planeVertex v,⟨mem_range_self v,hv⟩⟩⟩
  have spokeLink (f : F) (v : G.Vertex) (hv : v ∈ I f) :
      S.augmentedGraph.IsLink (q f v hv) (z f) (d.planeVertex v) :=
    Or.inl ⟨(S.faceCenter_eq f).symm,rfl⟩
  have data (f : F) (v : G.Vertex) (hv : v ∈ I f) :=
    polygonal_arc_has_directed_pieces (hb.edge_isArcBetween (spokeLink f v hv))
      (poly _ (spokeLink f v hv).edge_mem) (hb.ne_of_isLink (spokeLink f v hv))
  let spokes (f : F) (v : G.Vertex) (hv : v ∈ I f) : List Piece :=
    Classical.choose (data f v hv)
  let auxPoint (u : F ⊕ G.Edge) : E := u.elim z cut
  let pair (u : F ⊕ G.Edge) (v : G.Vertex) : List Piece :=
    match u with
    | .inl f => if hv : v ∈ I f then spokes f v hv else []
    | .inr e => if v = G.src e then L e else R e
  have pairChain (u : F ⊕ G.Edge) (v : G.Vertex)
      (hv : v ∈ hybridIncidence I u) :
    IsChainFrom (pair u v) (auxPoint u) (d.planeVertex v) := by
    rcases u with f|e
    · change v ∈ I f at hv
      change IsChainFrom (if h : v ∈ I f then spokes f v h else []) (z f) (d.planeVertex v)
      rw [dif_pos hv]
      exact ((Classical.choose_spec (data f v hv)).1).isChainFrom
    · change G.IncidentAt e v at hv
      rcases hv with eq|eq
      · subst v
        simp only [pair,auxPoint,Sum.elim_inr,if_pos rfl]
        intro f
        rw [(lDir e) f,add_comm]
      · subst v
        simp only [pair,auxPoint,Sum.elim_inr]
        split
        · rename_i h
          exact ((simple.1 e) h.symm).elim
        · exact (rDir e)
  let P : PlanePolylineLabelling (hybridRadialGraph I) := {
    point := fun t => t.elim auxPoint d.planeVertex
    pieces := fun x y => match x,y with
      | .inl u, .inr v => pair u v
      | .inr v, .inl u => pair u v
      | _,_ => []
    reversal := by
      rintro (u|u) (v|v) <;> exact List.Perm.refl _
    edgeChain := by
      rintro (u|v) (w|y) h
      · exact h.elim
      · exact pairChain u y h
      · intro f
        rw [pairChain w v h f,add_comm]
        rfl
      · exact h.elim }
  have sL (e : G.Edge) :
      P.pieces (Sum.inr (G.src e)) (Sum.inl (.inr e)) = L e := by
    simp only [P,pair,if_pos rfl]
  have sR (e : G.Edge) :
      P.pieces (Sum.inl (.inr e)) (Sum.inr (G.dst e)) = R e := by
    simp only [P,pair]
    split
    · rename_i h
      exact ((simple.1 e) h.symm).elim
    · rfl
  have spokeEq (f : F) (v : G.Vertex) (hv : v ∈ I f) :
      cover (pair (.inl f) v) = Graph.edgeArc b (q f v hv) := by
    change cover (if h : v ∈ I f then spokes f v h else []) = _
    rw [dif_pos hv]
    exact (Classical.choose_spec (data f v hv)).2
  have pairArc (u : F ⊕ G.Edge) (v : G.Vertex) (h : v ∈ hybridIncidence I u) :
      IsArcBetween (cover (pair u v)) (auxPoint u) (d.planeVertex v) := by
    rcases u with f|e
    · rw [spokeEq f v h]
      exact hb.edge_isArcBetween (spokeLink f v h)
    · change G.IncidentAt e v at h
      rcases h with h|h
      · subst v
        simp only [pair,auxPoint,Sum.elim_inr,if_pos rfl]
        exact (lArc e).reverse
      · subst v
        simp only [pair,auxPoint,Sum.elim_inr]
        split
        · rename_i h
          exact ((simple.1 e) h.symm).elim
        · exact rArc e
  have pairNondeg (u : F ⊕ G.Edge) (v : G.Vertex) (h : v ∈ hybridIncidence I u) :
      ∀ p ∈ pair u v, p.Nondeg := by
    rcases u with f|e
    · change v ∈ I f at h
      change ∀ p ∈ (if h : v ∈ I f then spokes f v h else []), p.Nondeg
      rw [dif_pos h]
      exact ((Classical.choose_spec (data f v h)).1).nondeg
    · simp only [pair]
      split
      · exact fun p hp => (oldClean e).nondeg p (List.mem_append_left _ hp)
      · exact fun p hp => (oldClean e).nondeg p (List.mem_append_right _ hp)
  have vertexAug (v : G.Vertex) : d.planeVertex v ∈ V(S.augmentedGraph) :=
    Or.inl (mem_range_self _)
  have faceAug (f : F) : z f ∈ V(S.augmentedGraph) :=
    Or.inr ⟨f,S.faceCenter_eq f⟩
  have faceOff (f : F) (v : G.Vertex) : z f ≠ d.planeVertex v := by
    intro e
    apply S.center_off f
    rw [S.center_exact,e]
    exact ⟨d.planeVertex v,Graph.vertexSet_subset_pointSet (mem_range_self v),rfl⟩
  refine ⟨⟨P,old,fun _ => rfl,fun _ => rfl,spokeEq,joinCov,?_,?_,?_,?_,?_,midNot,?_,oldClean,oldOpen,(fun e => (lDir e).append (rDir e)),(fun e => by rw [sL,sR])⟩⟩
  · intro e
    rw [sL,sR]
  · intro e
    rw [sL,sR]
    exact halves e
  · rintro (u|v) (w|y) h
    · exact h.elim
    · exact pairArc u y h
    · exact (pairArc w v h).reverse
    · exact h.elim
  · rintro (u|v) (w|y) h
    · exact h.elim
    · exact pairNondeg u y h
    · exact pairNondeg w v h
    · exact h.elim
  · rintro ((f|e)|v) ((g|j)|w) h <;>
      simp only [P,Sum.elim_inl,Sum.elim_inr,auxPoint] at h
    · exact congrArg (fun x : F => Sum.inl (Sum.inl x))
        (S.center_injective (by
          change (S.star f).center = (S.star g).center
          rw [S.center_exact f,S.center_exact g]
          exact congrArg Q23.External.planeHomeomorph h))
    · exact (midNot j (h ▸ faceAug f)).elim
    · exact (faceOff f w h).elim
    · exact (midNot e (h.symm ▸ faceAug g)).elim
    · exact congrArg (fun e : G.Edge => Sum.inl (Sum.inr e)) (midDistinct h)
    · exact (midNot e (h.symm ▸ vertexAug w)).elim
    · exact (faceOff g v h.symm).elim
    · exact (midNot j (h ▸ vertexAug v)).elim
    · exact congrArg Sum.inr (d.planeVertex_injective h)
  · intro e dir p q
    unfold PlanePolylineLabelling.label
    rw [sL,sR]
    simp only [old,parity_append]
    ring
end Q23.Repair
#print axioms Q23.Repair.actual_hybrid_labels_exist
