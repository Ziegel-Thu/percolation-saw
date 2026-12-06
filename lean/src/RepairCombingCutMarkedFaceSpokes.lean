import RepairCombingCutActualFaceSpokes
import RepairJordanProtectedHomeomorph

open Set
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- Pin the center at a specified point without changing any boundary
endpoint or introducing any intersection in the region. -/
theorem OpenRegionSpokes.exists_center_eq {ι : Type*} {U : Set Plane} {tip : ι → Plane}
    (S : OpenRegionSpokes U tip) (hU : IsOpen U) (conn : IsPreconnected U)
    (off : ∀ i, tip i ∉ U) (x : Plane) (hx : x ∈ U) :
    ∃ T : OpenRegionSpokes U tip, T.center = x := by
  obtain ⟨H,e,inv,fix⟩ := exists_region_supported_point_move hU conn S.center_mem hx
  let T : OpenRegionSpokes U tip := {
    center := H S.center
    center_mem := by rw [e]; exact hx
    arc := fun i t => H (S.arc i t)
    start := fun i => congrArg H (S.start i)
    finish := fun i => (congrArg H (S.finish i)).trans (fix (tip i) (off i))
    continuous := fun i => H.continuous.comp (S.continuous i)
    injective := fun i => H.injective.comp (S.injective i)
    inside := fun i t h => (Set.ext_iff.mp inv _).mp ⟨S.arc i t,S.inside i t h,rfl⟩
    only_common_center := fun _ _ h t u he => S.only_common_center h t u (H.injective he) }
  exact ⟨T,e⟩

/-- In particular the original representative of a bounded or unbounded
face can itself be the center of its radial incidence star. -/
theorem exists_marked_openRegionSpokes_for_face {β ι : Type*} [Finite ι]
    {G : Graph E β} [G.Finite] {a : β → ℝ → E} (drawing : Graph.IsDrawing G a)
    (poly : ∀ g ∈ E(G), Schoenflies.IsPolygonal (Graph.edgeArc a g))
    (twoConn : G.IsTwoConnected) (z : E) (off : z ∈ Graph.exterior G a)
    (tip : ι → Plane) (inj : Function.Injective tip)
    (on : ∀ i, tip i ∈ eucl '' frontier (Graph.face G a z)) :
    ∃ S : OpenRegionSpokes (eucl '' Graph.face G a z) tip, S.center = eucl z := by
  obtain ⟨S⟩ := exists_openRegionSpokes_for_face drawing poly twoConn z off tip inj on
  have ho := drawing.isOpen_face z
  apply S.exists_center_eq
  · exact Q23.External.planeHomeomorph.isOpenMap _ ho
  · exact (Graph.isConnected_face off).isPreconnected.image _ Q23.External.planeHomeomorph.continuous.continuousOn
  · intro i h
    obtain ⟨p,hp,ep⟩ := on i
    obtain ⟨q,hq,eq⟩ := h
    have he := Q23.External.planeHomeomorph.injective (ep.trans eq.symm)
    rw [he,frontier,ho.interior_eq] at hp
    exact hp.2 hq
  · exact ⟨z,Graph.mem_face off,rfl⟩

end Q23.Repair
#print axioms Q23.Repair.exists_marked_openRegionSpokes_for_face
