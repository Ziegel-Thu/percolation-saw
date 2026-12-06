import RepairSchoenfliesInside
import RepairCombingCutFaceStars
import Schoenflies.FaceCyclesLand

open Set
open scoped Graph

namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- In the actual plane, a bounded face whose frontier is a face cycle has
a genuine disk chart whose open image is that face, not a newly chosen side. -/
theorem exists_disk_for_bounded_face_cycle {β : Type*} {G : Graph E β}
    {a : β → ℝ → E} (drawing : Graph.IsDrawing G a) {z : E} {e : β}
    {u v : E} {L : List β} (faceCycle : Graph.IsFaceCycle G a z e u v L)
    (bounded : Bornology.IsBounded (Graph.face G a z)) :
    ∃ J : JordanDisk,
      J.openDisk = eucl '' Graph.face G a z ∧
      J.boundary = eucl '' frontier (Graph.face G a z) ∧
      Disjoint J.openDisk (eucl '' Graph.pointSet G a) := by
  let C := Graph.edgesCover a (e :: L)
  have hC : Schoenflies.IsJordanCurve C := drawing.cycle_isJordanCurve faceCycle.isCycle
  have pre : eucl ⁻¹' (eucl '' C) = C := Set.preimage_image_eq _ Q23.External.planeHomeomorph.injective
  obtain ⟨J,hJ⟩ := Q23.External.exists_repairJordanDisk
    (C := eucl '' C) (pre.symm ▸ hC)
  have hin := J.schoenflies_inside_eq
  rw [hJ,pre,← faceCycle.eq_inside_of_isBounded bounded] at hin
  have he : J.openDisk = eucl '' Graph.face G a z := by
    rw [hin,Q23.External.planeHomeomorph.surjective.image_preimage]
  refine ⟨J,he,?_,?_⟩
  · rw [faceCycle.frontier_eq]
    exact hJ
  · rw [he]
    apply Set.disjoint_left.mpr
    rintro p ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have hh := Graph.face_subset_exterior G a z hx
    exact hh ((Q23.External.planeHomeomorph.injective eq) ▸ hy)

theorem exists_disk_for_bounded_face {β : Type*} {G : Graph E β} [G.Finite]
    {a : β → ℝ → E} (drawing : Graph.IsDrawing G a)
    (poly : ∀ g ∈ E(G), Schoenflies.IsPolygonal (Graph.edgeArc a g))
    (twoConn : G.IsTwoConnected) (z : E) (off : z ∈ Graph.exterior G a)
    (bounded : Bornology.IsBounded (Graph.face G a z)) :
    ∃ J : JordanDisk,
      J.openDisk = eucl '' Graph.face G a z ∧
      J.boundary = eucl '' frontier (Graph.face G a z) ∧
      Disjoint J.openDisk (eucl '' Graph.pointSet G a) := by
  obtain ⟨_,_,_,_,h⟩ := Graph.face_cycles' drawing poly twoConn z off
  exact exists_disk_for_bounded_face_cycle drawing h bounded

/-- All bounded face-vertex incidences at once, without introducing an
intersection not already explained by the original chart and graph. -/
theorem bounded_face_radial_stars {β F : Type*} {G : Graph E β} [G.Finite]
    {a : β → ℝ → E} (drawing : Graph.IsDrawing G a)
    (poly : ∀ g ∈ E(G), Schoenflies.IsPolygonal (Graph.edgeArc a g))
    (twoConn : G.IsTwoConnected) (z : F → E)
    (off : ∀ f, z f ∈ Graph.exterior G a)
    (bounded : ∀ f, Bornology.IsBounded (Graph.face G a (z f)))
    (different : Function.Injective (fun f => Graph.face G a (z f))) :
    ∃ J : F → JordanDisk,
      (∀ f, (J f).openDisk = eucl '' Graph.face G a (z f)) ∧
      Nonempty (DiskFaceStars (eucl '' Graph.pointSet G a) J
        (fun f => {v : E // v ∈ V(G) ∧ v ∈ frontier (Graph.face G a (z f))})
        (fun _ v => eucl v.val)) := by
  classical
  choose J hJ hB hD using (fun f =>
    exists_disk_for_bounded_face drawing poly twoConn (z f) (off f) (bounded f))
  refine ⟨J,hJ,diskFaceStars_of_disjoint_open_faces _ J _ _ ?_ hD ?_ ?_ ?_⟩
  · intro f v
    rw [hB]
    exact ⟨v.val,v.property.2,rfl⟩
  · intro f g fg
    rw [hJ,hJ]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    rcases Graph.face_eq_or_disjoint (G := G) (drawing := a) (z f) (z g) with heq | hd
    · exact fg (different heq)
    · exact Set.disjoint_left.mp hd hx (Q23.External.planeHomeomorph.injective eq ▸ hy)
  · intro f x y e
    exact Subtype.ext (Q23.External.planeHomeomorph.injective e)
  · intro f v
    exact ⟨v.val,Graph.vertexSet_subset_pointSet v.property.1,rfl⟩

end Q23.Repair
#print axioms Q23.Repair.exists_disk_for_bounded_face
#print axioms Q23.Repair.bounded_face_radial_stars
