import RepairCombingCutFiniteSeamSort
import RepairCombingCutExactHybridMidpoint

open Set Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- Distinct parity from a known exterior point forces the candidate mark
to lie inside the actual disk, provided it is off the curve. At the same
time a second non-boundary mark with exterior parity is truly outside.
Only geometric constancy is used; no winding normalization is assumed. -/
theorem JordanDisk.parity_pair_places_marked_ring (D : JordanDisk) (L : List Piece)
    (trace : cover L = eucl ⁻¹' D.boundary) (closed : IsClosedChain L)
    (dir center hole ext : E) (hd : Schoenflies.Plane.IsDirection dir)
    (generic : ∀ t ∈ L, hgt dir t.1 ≠ hgt dir t.2)
    (hc : center ∉ cover L) (hh : hole ∉ cover L) (extOut : eucl ext ∉ D.closedDisk)
    (cenDiff : parity dir L center ≠ parity dir L ext)
    (holeSame : parity dir L hole = parity dir L ext) :
    eucl center ∈ D.openDisk ∧ eucl hole ∉ D.closedDisk := by
  have hIn : IsPreconnected (eucl ⁻¹' D.openDisk) :=
    Q23.External.planeHomeomorph.isPreconnected_preimage.mpr D.openDisk_isConnected.isPreconnected
  have hOut : IsPreconnected (eucl ⁻¹' D.closedDiskᶜ) := by
    rw [← D.schoenflies_outside_eq]
    exact (Schoenflies.jordan_curve_theorem D.boundary_isJordanCurve).isConnected_outside.isPreconnected
  have inClear : eucl ⁻¹' D.openDisk ⊆ (cover L)ᶜ := by
    intro x hx
    rw [trace]
    intro hB
    have hD : eucl x ∈ D.boundary := hB
    rw [D.boundary_eq_closed_sdiff_open] at hD
    exact hD.2 hx
  have outClear : eucl ⁻¹' D.closedDiskᶜ ⊆ (cover L)ᶜ := by
    intro x hx
    rw [trace]
    intro hB
    have hD : eucl x ∈ D.boundary := hB
    rw [D.boundary_eq_closed_sdiff_open] at hD
    exact hx hD.1
  have centerIn : eucl center ∈ D.openDisk := by
    by_contra h
    have out : eucl center ∉ D.closedDisk := by
      intro hi
      apply hc
      rw [trace]
      change eucl center ∈ D.boundary
      rw [D.boundary_eq_closed_sdiff_open]
      exact ⟨hi,h⟩
    exact cenDiff (parity_eq_of_isPreconnected hd generic closed hOut
      (fun _ hx => outClear hx) out extOut)
  refine ⟨centerIn,?_⟩
  intro holeCl
  have holeIn : eucl hole ∈ D.openDisk := by
    by_contra h
    apply hh
    rw [trace]
    change eucl hole ∈ D.boundary
    rw [D.boundary_eq_closed_sdiff_open]
    exact ⟨holeCl,h⟩
  have eq := parity_eq_of_isPreconnected hd generic closed hIn
    (fun _ hx => inClear hx) centerIn holeIn
  exact cenDiff (eq.trans holeSame)

end Q23.Repair
#print axioms Q23.Repair.JordanDisk.parity_pair_places_marked_ring
