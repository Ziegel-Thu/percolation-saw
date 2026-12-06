import Defs

namespace Q23.RepairPercolation

/-- Every infinite component misses the finite lattice box. -/
def NoInfiniteInBox (L : ℕ) : Set Environment :=
  {ω | ∀ v : Vertex, v ∈ box (0, 0) (L : ℝ) → ¬ inInfiniteCluster ω v}

/-- Quantitative finite-box failure estimate from closed-dual subcritical decay
and the outer dual boundary of finite open clusters. Those are genuine proof
dependencies (including p_c(Z²)=1/2); none is authorized as an external axiom. -/
def BoxFailureDecayBound (p : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 1 ≤ L →
    percolationMeasure p (NoInfiniteInBox L) ≤
      ENNReal.ofReal (C * ((L : ℝ) + 1) ^ 2 * Real.exp (-c * (L : ℝ)))

end Q23.RepairPercolation
