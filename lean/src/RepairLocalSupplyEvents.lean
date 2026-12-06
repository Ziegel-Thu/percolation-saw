import RepairLocalFailureData

namespace Q23.Repair

/-- A genuine local open circle, including strict enclosure of the entire
geometric square; not merely a named cycle with a promised crossing property. -/
def LocalOpenCircle (x : Vertex) (L : ℕ) : Set Environment :=
  {ω | ∃ C : EndpointLatticeCircle, C.isOpen ω ∧
    geometricBox (endpointVertexPoint x) (L : ℝ) ⊆ C.disk.openDisk ∧
    C.disk.boundary ⊆ geometricBox (endpointVertexPoint x) (2 * (L : ℝ))}

noncomputable def localSupplyScale (a : ℝ) (n : ℕ) : ℕ :=
  4 * ⌈a * Real.log ((n : ℝ) + 2) / 4⌉₊

/-- The only union over centers: O(n²) local requirements, before any path,
real inner radius H, or translated coarse grid is selected. -/
def CommonLocalGood (a : ℝ) (n : ℕ) : Set Environment :=
  {ω | ∀ x : Vertex, x ∈ box (0, 0) (5 * (n : ℝ)) →
    ω ∈ LocalOpenCircle x (localSupplyScale a n) ∧
      ∀ dir : Fin 2, ω ∈ LocalLongCrossing x (localSupplyScale a n) dir}

end Q23.Repair
