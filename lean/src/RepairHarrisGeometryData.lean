import RepairHarrisData

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

/-- Integer-coordinate square. Dual labels denote centers shifted by (1/2,1/2). -/
def square (lo hi : ℤ) : Set Vertex :=
  {v | lo ≤ v.1 ∧ v.1 ≤ hi ∧ lo ≤ v.2 ∧ v.2 ≤ hi}

/-- Sides: 0=left, 1=right, 2=top, 3=bottom. Corners may be on two sides. -/
def squareSide (lo hi : ℤ) (s : Fin 4) : Set Vertex :=
  {v | v ∈ square lo hi ∧
    if s = 0 then v.1 = lo else if s = 1 then v.1 = hi
    else if s = 2 then v.2 = hi else v.2 = lo}

def squareExteriorAdj (lo hi : ℤ) (ω : Environment) (x y : Vertex) : Prop :=
  openAdj ω x y ∧ ¬ (x ∈ square lo hi ∧ y ∈ square lo hi)

def squareExteriorCluster (lo hi : ℤ) (ω : Environment) (v : Vertex) : Set Vertex :=
  {w | Relation.ReflTransGen (squareExteriorAdj lo hi ω) v w}

/-- A genuine infinite open connection starting at the indicated side and using
no edge whose two endpoints are in the square. -/
def SquareArm (lo hi : ℤ) (s : Fin 4) : Set Environment :=
  {ω | ∃ v ∈ squareSide lo hi s, (squareExteriorCluster lo hi ω v).Infinite}

def SquareMiss (lo hi : ℤ) : Set Environment := ⋂ s : Fin 4, (SquareArm lo hi s)ᶜ

/-- The primal box [-n,n]² contains the physical dual box whose labels lie in
[-n,n-1]². This offset is essential; primal and dual boxes are not identical. -/
def ZhangEvent (n : ℕ) : Set Environment :=
  SquareArm (-(n : ℤ)) n 0 ∩ SquareArm (-(n : ℤ)) n 1 ∩
    dualEnvironment ⁻¹' SquareArm (-(n : ℤ)) (n - 1) 2 ∩
    dualEnvironment ⁻¹' SquareArm (-(n : ℤ)) (n - 1) 3

/-- The final finite obstruction consists of two actually open SAWs with a
physical primal edge crossing an actually open dual edge. -/
structure OpenDualCrossingWitness (ω : Environment) where
  primalRoot : Vertex
  dualRoot : Vertex
  primalLength : ℕ
  dualLength : ℕ
  primal : SAW primalRoot primalLength
  dual : SAW dualRoot dualLength
  primal_open : isOpenWalk ω primal
  dual_open : isOpenWalk (dualEnvironment ω) dual
  crossing : Edge
  mem_primal : crossing ∈ walkEdges primal
  mem_dual : dualEdge crossing ∈ walkEdges dual

/-- An edge and its complementary physical crossing cannot both be open. -/
theorem no_open_dual_crossing (ω : Environment) :
    ¬ Nonempty (OpenDualCrossingWitness ω) := by
  rintro ⟨W⟩
  have hp := W.primal_open W.crossing W.mem_primal
  have hd := W.dual_open (dualEdge W.crossing) W.mem_dual
  have he : dualEdge W.crossing = dualEdgeEquiv W.crossing := rfl
  simp [dualEnvironment, he, hp] at hd

/-- The true self-dual law is valid on arbitrary sets via the measurable
equivalence, not by falsely claiming deterministic primal/dual equality. -/
theorem half_dual_preimage_measure (A : Set Environment) :
    percolationMeasure (1 / 2) (dualEnvironment ⁻¹' A) = percolationMeasure (1 / 2) A := by
  calc
    _ = ((percolationMeasure (1 / 2)).map dualEnvironment) A :=
      (dualEnvironmentEquiv.measurableEmbedding.map_apply (percolationMeasure (1 / 2)) A).symm
    _ = _ := by rw [half_dual_preserving.map_eq]

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.no_open_dual_crossing
#print axioms Q23.RepairPercolation.Harris.half_dual_preimage_measure
