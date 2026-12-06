import RepairCombingCutNativeAnchorBags
import RepairCombingCutNativeStarModel
import RepairCombingCutUnchargedChain

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

namespace StarBagProjection
variable {G K : FiniteMultigraph} (P : StarBagProjection K G)

theorem project_card_le_filter (W : Finset G.Vertex) (retain : G.Vertex → Prop)
    [DecidablePred retain] (owned : ∀ x o, P.owner x = some o → retain x) :
    (P.project W).card ≤ (W.filter retain).card := by
  classical
  have pre (o : P.project W) : ∃ x, x ∈ W.filter retain ∧ P.owner x = some o.val := by
    obtain ⟨x,hx,he⟩ := P.mem_project.mp o.property
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,owned x o.val he⟩,he⟩
  let lift (o : P.project W) : W.filter retain :=
    ⟨(pre o).choose,(pre o).choose_spec.1⟩
  have inj : Function.Injective lift := by
    intro o o' e
    apply Subtype.ext
    exact Option.some.inj ((pre o).choose_spec.2.symm.trans
      ((congrArg (P.owner ∘ Subtype.val) e).trans (pre o').choose_spec.2))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective lift inj

theorem project_card_le (W : Finset G.Vertex) : (P.project W).card ≤ W.card := by
  classical
  simpa using P.project_card_le_filter W (fun _ => True) (fun _ _ _ => trivial)

end StarBagProjection

namespace ArcGraphSystem.FiniteModel
variable {V B : Type*} {R : ArcGraphSystem V B} (M : R.FiniteModel)

theorem labelled_incident_of_link {e : B} {x y : M.G.Vertex}
    (h : R.graph.IsLink e (R.point (M.vertexLabel x)) (R.point (M.vertexLabel y))) :
    M.G.Incident (M.edgeLabel.symm e) x y := by
  let g := M.edgeLabel.symm e
  have eg : M.edgeLabel g = e := M.edgeLabel.apply_symm_apply e
  have src := M.source g
  have dst := M.target g
  rw [eg] at src dst
  change
    (R.point (M.vertexLabel x) = R.point (R.src e) ∧ R.point (M.vertexLabel y) = R.point (R.dst e)) ∨
    (R.point (M.vertexLabel x) = R.point (R.dst e) ∧ R.point (M.vertexLabel y) = R.point (R.src e)) at h
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · exact Or.inl ⟨M.vertexLabel.injective (src.trans (R.injective u).symm),
      M.vertexLabel.injective (dst.trans (R.injective v).symm)⟩
  · exact Or.inr ⟨M.vertexLabel.injective (src.trans (R.injective v).symm),
      M.vertexLabel.injective (dst.trans (R.injective u).symm)⟩

end ArcGraphSystem.FiniteModel

namespace ActualFaceStarSystem
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
variable {F : Type*} {z : F → E} (S : ActualFaceStarSystem d.asPlaneGraph a z)
variable (drawn : Graph.IsDrawing d.asPlaneGraph a) (fullAug : E(S.augmentedGraph) = univ)
variable (M : (ArcGraphSystem.ofFullDrawing (S.augmentedGraph_isDrawing drawn) fullAug).FiniteModel)

noncomputable def retainedVertex (x : G.Vertex) : M.G.Vertex :=
  M.vertexLabel.symm ⟨d.planeVertex x,Or.inl (mem_range_self _)⟩

@[simp] theorem retainedVertex_label (x : G.Vertex) :
    (M.vertexLabel (S.retainedVertex drawn fullAug M x)).val = d.planeVertex x := by
  simp [retainedVertex]

theorem retainedVertex_injective : Function.Injective (S.retainedVertex drawn fullAug M) := by
  intro x y h
  apply d.planeVertex_injective
  simpa only [S.retainedVertex_label] using congrArg (fun v => (M.vertexLabel v).val) h

theorem lifted_incident (full : d.localEdges = univ) {e : G.Edge} {x y : G.Vertex}
    (h : G.Incident e x y) :
    M.G.Incident (M.edgeLabel.symm (.inl e)) (S.retainedVertex drawn fullAug M x)
      (S.retainedVertex drawn fullAug M y) := by
  apply M.labelled_incident_of_link
  apply (ArcGraphSystem.ofFullDrawing_link_iff _ _ _ _ _).mpr
  apply S.augmented_old_link
  have he : e ∈ d.localEdges := full.symm ▸ mem_univ _
  change d.asPlaneGraph.IsLink e (M.vertexLabel (S.retainedVertex drawn fullAug M x)).val
    (M.vertexLabel (S.retainedVertex drawn fullAug M y)).val
  rw [S.retainedVertex_label,S.retainedVertex_label]
  exact ⟨he,h.imp
    (fun h => ⟨congrArg d.planeVertex h.1.symm,congrArg d.planeVertex h.2.symm⟩)
    (fun h => ⟨congrArg d.planeVertex h.2.symm,congrArg d.planeVertex h.1.symm⟩)⟩

noncomputable def retainedHom (full : d.localEdges = univ) :
    LocalDrawing.support G →g M.adjacency where
  toFun := S.retainedVertex drawn fullAug M
  map_rel' := by
    rintro x y ⟨e,h,ne⟩
    exact ⟨fun eq => ne (S.retainedVertex_injective drawn fullAug M eq),
      _,S.lifted_incident drawn fullAug M full h⟩

theorem attached_to_retained (hTip : ∀ f, Nonempty (FaceIncidenceVertex d.asPlaneGraph a (z f)))
    (x : M.G.Vertex) (hx : x ∉ range (S.retainedVertex drawn fullAug M)) :
    ∃ u, M.adjacency.Adj x (S.retainedVertex drawn fullAug M u) := by
  have hv := (M.vertexLabel x).property
  rcases hv with ⟨u,hu⟩|⟨f,hf⟩
  · exact (hx ⟨u,M.vertexLabel.injective (Subtype.ext ((S.retainedVertex_label drawn fullAug M u).trans hu))⟩).elim
  · obtain ⟨i⟩ := hTip f
    obtain ⟨u,hu⟩ := i.property.1
    refine ⟨u,fun ex => hx ⟨u,ex.symm⟩,?_⟩
    refine ⟨M.edgeLabel.symm (.inr ⟨f,i⟩),?_⟩
    apply M.labelled_incident_of_link
    apply (ArcGraphSystem.ofFullDrawing_link_iff _ _ _ _ _).mpr
    change S.augmentedGraph.IsLink (.inr ⟨f,i⟩) (M.vertexLabel x).val
      (M.vertexLabel (S.retainedVertex drawn fullAug M u)).val
    rw [← hf,S.retainedVertex_label,hu]
    exact (S.augmented_spoke f i).symm

noncomputable def droppedStarProjection (full : d.localEdges = univ) :
    StarBagProjection G M.G := by
  classical
  let v := S.retainedVertex drawn fullAug M
  let owner (x : M.G.Vertex) : Option G.Vertex :=
    if h : x ∈ range v then some h.choose else none
  have own (x : G.Vertex) : owner (v x) = some x := by
    unfold owner
    rw [dif_pos (mem_range_self x)]
    exact congrArg some (S.retainedVertex_injective drawn fullAug M (Classical.choose_spec (mem_range_self x)))
  refine ⟨owner,v,own,?_,?_⟩
  · intro o x e
    have hx : x ∈ range v := by
      by_contra h
      have no : owner x = none := dif_neg h
      rw [no] at e
      contradiction
    have eo : hx.choose = o := Option.some.inj (by simpa only [owner,dif_pos hx] using e)
    exact Or.inl ((congrArg v eo.symm).trans hx.choose_spec).symm
  · intro e
    obtain h|h := S.lifted_incident drawn fullAug M full
      (e := e) (x := G.src e) (y := G.dst e) (Or.inl ⟨rfl,rfl⟩)
    · exact ⟨_,Or.inl ⟨(congrArg owner h.1).trans (own _),(congrArg owner h.2).trans (own _)⟩⟩
    · exact ⟨_,Or.inr ⟨(congrArg owner h.2).trans (own _),(congrArg owner h.1).trans (own _)⟩⟩

theorem droppedStarProjection_owned_old (full : d.localEdges = univ)
    (x : M.G.Vertex) (o : G.Vertex)
    (h : (S.droppedStarProjection drawn fullAug M full).owner x = some o) :
    x ∈ range (S.retainedVertex drawn fullAug M) := by
  rcases (S.droppedStarProjection drawn fullAug M full).owns_spoke h with hx|⟨e,he⟩
  · exact ⟨o,hx.symm⟩
  · by_contra hn
    have no : (S.droppedStarProjection drawn fullAug M full).owner x = none := dif_neg hn
    rw [no] at h
    contradiction

end ActualFaceStarSystem
end Q23.Repair
#print axioms Q23.Repair.StarBagProjection.project_card_le_filter
#print axioms Q23.Repair.ActualFaceStarSystem.retainedHom
#print axioms Q23.Repair.ActualFaceStarSystem.attached_to_retained
#print axioms Q23.Repair.ActualFaceStarSystem.droppedStarProjection
