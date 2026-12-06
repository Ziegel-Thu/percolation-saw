import RepairCombingCutMarkedFaceSpokes

open Set
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
abbrev FaceIncidenceVertex {β : Type*} (G : Graph E β) (a : β → ℝ → E) (z : E) :=
  {v : E // v ∈ V(G) ∧ v ∈ frontier (Graph.face G a z)}

/-- Actual simultaneous incidences across all selected faces, including the
unbounded one. Open spokes meet the old drawing only at their old endpoint. -/
structure ActualFaceStarSystem {β F : Type*} (G : Graph E β)
    (a : β → ℝ → E) (z : F → E) where
  star : ∀ f, OpenRegionSpokes (eucl '' Graph.face G a (z f))
    (fun v : FaceIncidenceVertex G a (z f) => eucl v.val)
  center_exact : ∀ f, (star f).center = eucl (z f)
  center_off : ∀ f, (star f).center ∉ eucl '' Graph.pointSet G a
  center_injective : Function.Injective (fun f => (star f).center)
  carrier : ∀ f i t, (star f).arc i t ∈ eucl '' Graph.pointSet G a ↔ t = intervalOne
  at_center : ∀ f g i t, (star g).arc i t = (star f).center → f = g ∧ t = intervalZero
  cross : ∀ ⦃f g⦄, f ≠ g → ∀ i j t u, (star f).arc i t = (star g).arc j u →
    t = intervalOne ∧ u = intervalOne ∧ i.val = j.val

theorem exists_actual_face_star_system {β F : Type*} {G : Graph E β} [G.Finite]
    {a : β → ℝ → E} (drawing : Graph.IsDrawing G a)
    (poly : ∀ g ∈ E(G), Schoenflies.IsPolygonal (Graph.edgeArc a g))
    (twoConn : G.IsTwoConnected) (z : F → E)
    (off : ∀ f, z f ∈ Graph.exterior G a)
    (different : Function.Injective (fun f => Graph.face G a (z f))) :
    Nonempty (ActualFaceStarSystem G a z) := by
  classical
  let S := eucl '' Graph.pointSet G a
  let U (f : F) := eucl '' Graph.face G a (z f)
  let fin (f : F) : Finite (FaceIncidenceVertex G a (z f)) :=
    (Graph.finite_vertexSet (G := G)).subset (fun _ h => h.1) |>.to_subtype
  have hStar (f : F) : ∃ S : OpenRegionSpokes (U f)
      (fun v : FaceIncidenceVertex G a (z f) => eucl v.val), S.center = eucl (z f) := by
    letI := fin f
    exact exists_marked_openRegionSpokes_for_face drawing poly twoConn (z f) (off f)
      _ (fun _ _ e => Subtype.ext (Q23.External.planeHomeomorph.injective e))
      (fun i => ⟨i.val,i.property.2,rfl⟩)
  choose star exactCenter using hStar
  have dis (f : F) : Disjoint (U f) S := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact (Graph.face_subset_exterior G a (z f) hx) (Q23.External.planeHomeomorph.injective e ▸ hy)
  have pair (f g : F) (fg : f ≠ g) : Disjoint (U f) (U g) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    rcases Graph.face_eq_or_disjoint (G := G) (drawing := a) (z f) (z g) with equ | h
    · exact fg (different equ)
    · exact disjoint_left.mp h hx (Q23.External.planeHomeomorph.injective e ▸ hy)
  have off' (f : F) : (star f).center ∉ S :=
    fun h => disjoint_left.mp (dis f) (star f).center_mem h
  have meets (f : F) (i : FaceIncidenceVertex G a (z f)) (t : UnitInterval) :
      (star f).arc i t ∈ S ↔ t = intervalOne := by
    constructor
    · intro h
      by_contra ht
      exact disjoint_left.mp (dis f) ((star f).inside i t ht) h
    · intro h
      rw [h,(star f).finish]
      exact ⟨i.val,Graph.vertexSet_subset_pointSet i.property.1,rfl⟩
  refine ⟨⟨star,exactCenter,off',?_,meets,?_,?_⟩⟩
  · intro f g eq
    change (star f).center = (star g).center at eq
    by_contra h
    exact disjoint_left.mp (pair f g h) (star f).center_mem (eq.symm ▸ (star g).center_mem)
  · intro f g i t e
    have ht : t ≠ intervalOne := by
      intro h
      exact off' f (e ▸ (meets g i t).2 h)
    have eq : f = g := by
      by_contra h
      exact disjoint_left.mp (pair f g h) (star f).center_mem (e ▸ (star g).inside i t ht)
    subst f
    exact ⟨rfl,(star g).injective i (e.trans ((star g).start i).symm)⟩
  · intro f g ne i j t u e
    have ht : t = intervalOne := by
      by_contra hn
      by_cases hu : u = intervalOne
      · exact hn ((meets f i t).1 (e.symm ▸ (meets g j u).2 hu))
      · exact disjoint_left.mp (pair f g ne) ((star f).inside i t hn)
          (e.symm ▸ (star g).inside j u hu)
    have hu := (meets g j u).1 (e ▸ (meets f i t).2 ht)
    refine ⟨ht,hu,Q23.External.planeHomeomorph.injective ?_⟩
    rwa [ht,hu,(star f).finish,(star g).finish] at e
end Q23.Repair
#print axioms Q23.Repair.exists_actual_face_star_system
