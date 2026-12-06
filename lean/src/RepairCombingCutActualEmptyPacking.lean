import RepairCombingCutTerminalAllVertices
import RepairCombingCutRestrictedPolylineModel
import RepairCombingCutCappedNumeric

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

/-- The empty packing low-width case uses the complete drawn hybrid
graph, with no cap. Its rooted radius is obtained from the one actual
hole face, while the edge/vertex projection restores the original
graph labels and leaves all auxiliary face centers uncharged. -/
theorem actual_empty_packing_bags
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) (ha : Graph.IsDrawing d.asPlaneGraph a)
    {S : ActualFaceStarSystem d.asPlaneGraph a A.z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E}
    (R : ActualHybridLabels d S b) (emb : PolylineEmbedded R.label)
    (hole : OverlayFace A.routes.full) (r : ℕ) (hr : 4 ≤ r)
    (rad : ∀ g, Sum.inl (.inl hole) ∈
      frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z)) (.inl (.inl g)) (2*(r+1))) :
    ∃ (J : Type) (_ : PartialOrder J), Nonempty (AnnularSectionBags G (18*(r+1)+1) J) := by
  classical
  letI := A.finiteFaces
  let V := ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)
  let H := hybridRadialGraph (nativeFaceIncidence d a A.z)
  let ends {x y : V} (_ : H.Adj x y) : x ∈ (univ : Set V) ∧ y ∈ (univ : Set V) :=
    ⟨mem_univ _,mem_univ _⟩
  let M := emb.restrictedFiniteModel (H' := H) le_rfl univ (fun {_ _} h => ends h)
  let pos (x : V) := M.vertexLabel.symm ⟨x,mem_univ _⟩
  have pval (x : V) : (M.vertexLabel (pos x)).val = x :=
    congrArg Subtype.val (M.vertexLabel.apply_symm_apply ⟨x,mem_univ _⟩)
  have adj (x y : V) : M.adjacency.Adj (pos x) (pos y) ↔ H.Adj x y := by
    have h := emb.restrictedFiniteModel_adj (H' := H) le_rfl univ
      (fun {_ _} e => ends e) (pos x) (pos y)
    change M.adjacency.Adj (pos x) (pos y) ↔ H.Adj (M.vertexLabel (pos x)).val
      (M.vertexLabel (pos y)).val at h
    rwa [pval,pval] at h
  let hom : H →g M.adjacency := ⟨pos, fun {x y} h => (adj x y).mpr h⟩
  have surj : Function.Surjective pos := by
    intro x
    refine ⟨(M.vertexLabel x).val,?_⟩
    change M.vertexLabel.symm ⟨(M.vertexLabel x).val,_⟩ = x
    exact M.vertexLabel.symm_apply_apply x
  have hAdj (x y : V) (h : H.Adj x y) : ∃ f : M.G.Edge, M.G.Incident f (pos x) (pos y) :=
    ((adj x y).mpr h).2
  let owner (x : M.G.Vertex) : Option G.Vertex :=
    match (M.vertexLabel x).val with
    | .inl (.inl _) => none
    | .inl (.inr e) => some (G.src e)
    | .inr v => some v
  have ownOld (v : G.Vertex) : owner (pos (.inr v)) = some v := by simp [owner,pval]
  have ownMid (e : G.Edge) : owner (pos (.inl (.inr e))) = some (G.src e) := by simp [owner,pval] <;> rfl
  let projection : StarBagProjection G M.G := by
    refine ⟨owner,fun v => pos (.inr v),ownOld,?_,?_⟩
    · intro v x h
      obtain ⟨y,rfl⟩ := surj x
      rcases y with (g|e)|u
      · simp [owner,pval] at h
      · have hv := Option.some.inj ((ownMid e).symm.trans h)
        subst v
        exact Or.inr (hAdj (.inr (G.src e)) (.inl (.inr e)) (Or.inl rfl))
      · have hv := Option.some.inj ((ownOld u).symm.trans h)
        subst v
        exact Or.inl rfl
    · intro e
      obtain ⟨f,hh⟩ := hAdj (.inl (.inr e)) (.inr (G.dst e)) (Or.inr rfl)
      refine ⟨f,?_⟩
      rcases hh with hh|hh
      · exact Or.inl ⟨(congrArg owner hh.1).trans (ownMid e),
          (congrArg owner hh.2).trans (ownOld (G.dst e))⟩
      · exact Or.inr ⟨(congrArg owner hh.2).trans (ownMid e),
          (congrArg owner hh.1).trans (ownOld (G.dst e))⟩
  let root : V := .inl (.inl hole)
  have walks (v : V) : ∃ W : M.adjacency.Walk (pos v) (pos root), W.length ≤ 2*(r+1)+2 := by
    obtain ⟨w,hw⟩ := all_hybrid_vertices_empty_radius A ha hole (2*(r+1)) rad v
    exact ⟨w.map hom,by simpa using hw⟩
  have conn : M.adjacency.Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨pos root,fun x => ?_⟩
    obtain ⟨v,rfl⟩ := surj x
    obtain ⟨w,_⟩ := walks v
    exact ⟨w.reverse⟩
  have hw : ∀ x, twoRootDistance (LocalDrawing.support M.G) (pos root) (pos root) x ≤ 2*r+5 := by
    intro x
    obtain ⟨v,rfl⟩ := surj x
    obtain ⟨w,hw⟩ := walks v
    unfold twoRootDistance
    rw [← M.adjacency_eq_support]
    apply (min_le_left _ _).trans
    exact (SimpleGraph.dist_le w).trans (by simpa using (show w.length ≤ 2*r+5 by omega))
  have simple : SimpleFiniteGraph M.G := emb.restrictedFiniteModel_simple le_rfl univ
    (fun {_ _} h => ends h)
  obtain ⟨J,ord,X,_,covers,_⟩ := M.localDraw.projected_full_hybrid_band_bags_at_capacity
    simple M.full (M.adjacency_eq_support ▸ conn) (pos root) (pos root) (pos root) r hr hw projection
    (∅ : Finset G.Vertex) (by simp)
  letI := ord
  exact ⟨J,ord,⟨X.toAnnular rfl covers⟩⟩

end Q23.Repair
#print axioms Q23.Repair.actual_empty_packing_bags
