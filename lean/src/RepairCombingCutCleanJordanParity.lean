import RepairCombingCutNativeFrontierAccess
import Schoenflies.PrePolygonSep

open Set Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- A clean atom list tracing a Jordan curve has the normalized ray
parities one on the inside and zero on the outside, independently of
how the physical curve was subdivided or how segments were oriented. -/
theorem cleanJordanParity {L : List Piece} (clean : CleanAtomicOverlay L)
    (curve : Schoenflies.IsJordanCurve (cover L)) (closed : IsClosedChain L)
    {dir : E} (hdir : Schoenflies.Plane.IsDirection dir)
    (gen : ∀ P ∈ L, hgt dir P.1 ≠ hgt dir P.2) :
    (∀ x ∈ inside (cover L), parity dir L x = 1) ∧
      (∀ x ∈ outside (cover L), parity dir L x = 0) := by
  classical
  have hL : L ≠ [] := by
    intro h
    have hn := curve.nonempty
    rw [h,cover_nil] at hn
    exact Set.not_nonempty_empty hn
  obtain ⟨P,hP⟩ : ∃ P, P ∈ L := by
    cases L with
    | nil => exact (hL rfl).elim
    | cons p L => exact ⟨p,List.mem_cons_self⟩
  let x : openSegment ℝ P.1 P.2 := ⟨midpoint ℝ P.1 P.2,midpoint_mem_openSegment _ _⟩
  let W := (atomicWindowAt clean dir hdir gen P hP x).val
  have hW := (atomicWindowAt clean dir hdir gen P hP x).property
  have on : (W.a,W.b) ∈ L := by
    rw [hW.1,hW.2.1,Prod.eta]
    exact hP
  let u := W.p - W.t₀ • dir
  let v := W.p + W.t₀ • dir
  have hu : u ∈ W.minusFace := W.nearby_minus W.tpos le_rfl
  have hv : v ∈ W.plusFace := W.nearby_plus W.tpos le_rfl
  have sum := (W.frontier_step (List.Subset.refl L) clean.nodup hu hv).parity_eq hdir gen closed
  rw [decide_eq_true on] at sum
  have ne : parity dir L u ≠ parity dir L v := by
    intro h
    rw [h,add_self_zmod_two] at sum
    exact zero_ne_one sum
  have uClear : u ∉ cover L := connectedComponentIn_subset _ _ hu
  have vClear : v ∉ cover L := connectedComponentIn_subset _ _ hv
  have sep := Schoenflies.jordan_curve_theorem curve
  exact ⟨fun _ hx => parity_eq_one_of_mem_inside_cover hdir gen closed sep uClear vClear ne hx,
    fun _ hx => parity_eq_zero_of_mem_outside_cover hdir gen closed sep hx⟩

/-- Relative parity can now be transferred across two clean Jordan
realizations of the same marked side. This is a geometric equality, not
an assertion that their atom lists are equal or have the same length. -/
theorem cleanJordanParity_eq_of_marked_side {L K : List Piece}
    (cL : CleanAtomicOverlay L) (cK : CleanAtomicOverlay K)
    (jL : Schoenflies.IsJordanCurve (cover L)) (jK : Schoenflies.IsJordanCurve (cover K))
    (cl : IsClosedChain L) (ck : IsClosedChain K)
    {dir z : E} (hdir : Schoenflies.Plane.IsDirection dir)
    (genL : ∀ P ∈ L, hgt dir P.1 ≠ hgt dir P.2)
    (genK : ∀ P ∈ K, hgt dir P.1 ≠ hgt dir P.2)
    (oL : z ∉ cover L) (oK : z ∉ cover K)
    (side : z ∈ inside (cover L) ↔ z ∈ inside (cover K)) :
    parity dir L z = parity dir K z := by
  have hL := cleanJordanParity cL jL cl hdir genL
  have hK := cleanJordanParity cK jK ck hdir genK
  by_cases h : z ∈ inside (cover L)
  · exact (hL.1 z h).trans (hK.1 z (side.mp h)).symm
  · have hn : z ∉ inside (cover K) := fun hi => h (side.mpr hi)
    have outL : z ∈ outside (cover L) := by
      have both : z ∈ inside (cover L) ∪ outside (cover L) := by rw [inside_union_outside]; exact oL
      exact both.resolve_left h
    have outK : z ∈ outside (cover K) := by
      have both : z ∈ inside (cover K) ∪ outside (cover K) := by rw [inside_union_outside]; exact oK
      exact both.resolve_left hn
    exact (hL.2 z outL).trans (hK.2 z outK).symm

end Q23.Repair
#print axioms Q23.Repair.cleanJordanParity
#print axioms Q23.Repair.cleanJordanParity_eq_of_marked_side
