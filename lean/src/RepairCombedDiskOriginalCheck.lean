import RepairLocalStep

namespace Q23.Repair

/-- Independent downstream type check of the preserved source statement. -/
example (hcombing : LocalAnnulusCombing)
    (ω : Environment) (A : ℝ) (n : ℕ)
    (hsize : 3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 ≤ n ^ 3)
    (hbands : ∀ x : Vertex, x ∈ box (0, 0) (2 * (n : ℝ)) → ThreeBandsAt ω A n x)
    (v : Vertex) (hv : v ∈ box (0, 0) (n : ℝ)) (γ : SAW v n) (P : RepairWalk v)
    (hlen : P.1 ≤ n + (defectEdges ω γ).card * boxBudgetSize A n)
    (hsub : defectEdges ω P.2 ⊆ defectEdges ω γ) (e : Edge) (he : e ∈ defectEdges ω P.2) :
    CombedDiskData ω A n v P e :=
  combedDiskData_of_combing hcombing ω A n hsize hbands v hv γ P hlen hsub e he

end Q23.Repair

#print axioms Q23.Repair.combedDiskData_of_combing
