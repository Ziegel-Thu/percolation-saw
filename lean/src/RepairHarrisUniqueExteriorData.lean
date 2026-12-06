import RepairHarrisUniqueData

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

/-- Diamonds, rather than square boxes, are used for the three internally
disjoint routes in the local finite-energy surgery. -/
def diamond (n : ℕ) : Set Vertex := {v | v.1.natAbs + v.2.natAbs ≤ n}

def exteriorAdj (n : ℕ) (ω : Environment) (x y : Vertex) : Prop :=
  openAdj ω x y ∧ ¬ (x ∈ diamond n ∧ y ∈ diamond n)

def exteriorCluster (n : ℕ) (ω : Environment) (v : Vertex) : Set Vertex :=
  {w | Relation.ReflTransGen (exteriorAdj n ω) v w}

def ThreeExterior (n : ℕ) : Set Environment := {ω |
  ∃ a : Fin 3 → Vertex,
    (∀ i, (a i).1.natAbs + (a i).2.natAbs = n ∧ (exteriorCluster n ω (a i)).Infinite) ∧
    ∀ i j, i ≠ j → a j ∉ exteriorCluster n ω (a i)}

end Q23.RepairPercolation.Harris
