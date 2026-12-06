import RepairNormalizationData

namespace Q23.Repair.Normalization

/-- Actual positive quotient physical IDs retained by Q, counted once. -/
noncomputable def quotientCharge {H : FiniteMultigraph} (S0 Q : GraphCycle H) : ℕ := by
  classical
  exact ((Finset.univ.image S0.edge).filter fun e => e ∈ Q.edgeSet).card


end Q23.Repair.Normalization
