import RepairHarrisUniqueData

namespace Q23.RepairPercolation.Harris

/-- The actual finite indicator count, not a supplied density field. -/
noncomputable def trifurcationCount (n : ℕ) (ω : Environment) : ℝ := by
  classical
  exact ∑ v ∈ originBoxVertices n, if Trifurcation ω v then 1 else 0

end Q23.RepairPercolation.Harris
