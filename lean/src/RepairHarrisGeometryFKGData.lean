import RepairHarrisGeometryData

open Set
namespace Q23.RepairPercolation.Harris

/-- Finite-distance exterior arm: some side root has a finite open exterior
path to a vertex outside a finite lattice box. First-exit truncation makes this
a cylinder event even though the definition quantifies over all finite paths. -/
def SquareArmCutoff (lo hi : ℤ) (s : Fin 4) (m : ℕ) : Set Environment :=
  {ω | ∃ v ∈ squareSide lo hi s, ∃ w : Vertex,
    w ∉ (originBoxVertices m : Set Vertex) ∧ w ∈ squareExteriorCluster lo hi ω v}

def SquareMissCutoff (lo hi : ℤ) (m : ℕ) : Set Environment :=
  ⋂ s : Fin 4, (SquareArmCutoff lo hi s m)ᶜ

end Q23.RepairPercolation.Harris
