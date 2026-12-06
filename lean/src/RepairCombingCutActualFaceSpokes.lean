import RepairCombingCutExteriorSpokes
import RepairCombingCutBoundedFaceDisk

open Set
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- A genuine graph face with a cycle as frontier admits the whole star
within that exact face, whether the bounded face or the exterior. -/
theorem exists_openRegionSpokes_for_face_cycle {β ι : Type*} [Finite ι]
    {G : Graph E β} {a : β → ℝ → E} (drawing : Graph.IsDrawing G a)
    {z : E} {e : β} {u v : E} {L : List β}
    (faceCycle : Graph.IsFaceCycle G a z e u v L)
    (tip : ι → Plane) (inj : Function.Injective tip)
    (on : ∀ i, tip i ∈ eucl '' frontier (Graph.face G a z)) :
    Nonempty (OpenRegionSpokes (eucl '' Graph.face G a z) tip) := by
  let C := Graph.edgesCover a (e :: L)
  have hC : Schoenflies.IsJordanCurve C := drawing.cycle_isJordanCurve faceCycle.isCycle
  have pre : eucl ⁻¹' (eucl '' C) = C :=
    Set.preimage_image_eq _ Q23.External.planeHomeomorph.injective
  obtain ⟨J,hJ⟩ := Q23.External.exists_repairJordanDisk (C := eucl '' C) (pre.symm ▸ hC)
  have on' (i : ι) : tip i ∈ J.boundary := by rw [hJ]; simpa only [C,faceCycle.frontier_eq] using on i
  rcases faceCycle.eq_inside_or_outside with hi|ho
  · have h := J.schoenflies_inside_eq
    rw [hJ,pre,← hi] at h
    have eq : J.openDisk = eucl '' Graph.face G a z := by
      rw [h,Q23.External.planeHomeomorph.surjective.image_preimage]
    obtain ⟨S⟩ := J.exists_interiorSpokes tip inj on'
    exact ⟨eq ▸ S.toOpenRegion⟩
  · have h := J.schoenflies_outside_eq
    rw [hJ,pre,← ho] at h
    have eq : J.closedDiskᶜ = eucl '' Graph.face G a z := by
      rw [h,Q23.External.planeHomeomorph.surjective.image_preimage]
    rw [← eq]
    exact J.exists_exteriorSpokes tip inj on'

theorem exists_openRegionSpokes_for_face {β ι : Type*} [Finite ι]
    {G : Graph E β} [G.Finite] {a : β → ℝ → E} (drawing : Graph.IsDrawing G a)
    (poly : ∀ g ∈ E(G), Schoenflies.IsPolygonal (Graph.edgeArc a g))
    (twoConn : G.IsTwoConnected) (z : E) (off : z ∈ Graph.exterior G a)
    (tip : ι → Plane) (inj : Function.Injective tip)
    (on : ∀ i, tip i ∈ eucl '' frontier (Graph.face G a z)) :
    Nonempty (OpenRegionSpokes (eucl '' Graph.face G a z) tip) := by
  obtain ⟨_,_,_,_,h⟩ := Graph.face_cycles' drawing poly twoConn z off
  exact exists_openRegionSpokes_for_face_cycle drawing h tip inj on

end Q23.Repair
#print axioms Q23.Repair.exists_openRegionSpokes_for_face
