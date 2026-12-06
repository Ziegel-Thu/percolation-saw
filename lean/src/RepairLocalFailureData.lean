import RepairEndpointData

namespace Q23.Repair

def longCoordinate (dir : Fin 2) (p : Plane) : ℝ := if dir.val = 0 then p.1 else p.2
def transverseCoordinate (dir : Fin 2) (p : Plane) : ℝ := if dir.val = 0 then p.2 else p.1

def localLongRectangle (x : Vertex) (L : ℕ) (dir : Fin 2) : Set Plane :=
  {p | longCoordinate dir (endpointVertexPoint x) ≤ longCoordinate dir p ∧
    longCoordinate dir p ≤ longCoordinate dir (endpointVertexPoint x) + 20 * (L : ℝ) ∧
    |transverseCoordinate dir p - transverseCoordinate dir (endpointVertexPoint x)| ≤ (L : ℝ) / 4}

/-- An actual open SAW longitudinal crossing, including the whole straight
polygonal trace, not just its lattice vertices. -/
def LocalLongCrossing (x : Vertex) (L : ℕ) (dir : Fin 2) : Set Environment :=
  {ω | ∃ v : Vertex, ∃ m : ℕ, ∃ γ : SAW v m, isOpenWalk ω γ ∧
    longCoordinate dir (endpointVertexPoint (γ.vertices 0)) =
      longCoordinate dir (endpointVertexPoint x) ∧
    longCoordinate dir (endpointVertexPoint (γ.vertices (Fin.last m))) =
      longCoordinate dir (endpointVertexPoint x) + 20 * (L : ℝ) ∧
    endpointWalkTrace γ ⊆ localLongRectangle x L dir}

end Q23.Repair
