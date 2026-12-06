import RepairHarrisUniqueSurgery

namespace Q23.RepairPercolation.Harris

theorem audit_exact_original_three_exterior_finite_surgery (n : ℕ) (hn : 0 < n) (ω : Environment)
    (hω : ω ∈ ThreeExterior n) :
    ∃ I J : Finset Edge, ∃ v : Vertex,
      Trifurcation (forceFinite I (fun e => decide (e ∈ J)) ω) v := three_exterior_finite_surgery n hn ω hω

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.audit_exact_original_three_exterior_finite_surgery
