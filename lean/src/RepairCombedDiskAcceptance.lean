import RepairCombedDiskChoice
import RepairCombedDiskSupport
import RepairCombedDiskTransfer

namespace Q23.Repair

/-- Composition-only acceptance gate. Two explicitly typed mathematical
obligations remain as arguments; this is not the completed source theorem. -/
theorem combed_disk_application_acceptance
    (protectedGraph : CombedProtectedBuilder)
    (native : ∀ {a q : ℕ} (B : PhysicalBand a q) (i : Fin a),
      0 < i.val → i.val+1 < a → ∀ j : Fin q, Nonempty (CombedNativeRailContact B i j))
    (hcombing : LocalAnnulusCombing)
    (ω : Environment) (A : ℝ) (n : ℕ)
    (hsize : 3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 ≤ n ^ 3)
    (hbands : ∀ x : Vertex, x ∈ box (0, 0) (2 * (n : ℝ)) → ThreeBandsAt ω A n x)
    (v : Vertex) (hv : v ∈ box (0, 0) (n : ℝ)) (γ : SAW v n) (P : RepairWalk v)
    (hlen : P.1 ≤ n + (defectEdges ω γ).card * boxBudgetSize A n)
    (hsub : defectEdges ω P.2 ⊆ defectEdges ω γ) (e : Edge) (he : e ∈ defectEdges ω P.2) :
    CombedDiskData ω A n v P e :=
  combedDiskData_from_protected_application hcombing actual_combed_band_choice protectedGraph
    (combed_central_circle_of_indexed_crossings
      (combed_indexed_crossings_of_one_rail (combed_one_rail_of_native @native)))
    ω A n hsize hbands v hv γ P hlen hsub e he

end Q23.Repair
#print axioms Q23.Repair.combed_disk_application_acceptance

namespace Q23.Repair

/-- Genuine central-circle proof, with every actual crossing section of
the recovered walk, not just a count of connected contacts. -/
theorem actual_combed_central_circle : CombedCentralCircle :=
  combed_central_circle_of_indexed_crossings
    (combed_indexed_crossings_of_one_rail
      (combed_one_rail_of_native @PhysicalBand.native_row_contact))

end Q23.Repair
#print axioms Q23.Repair.actual_combed_central_circle

namespace Q23.Repair

theorem combed_disk_application_of_protected
    (protectedGraph : CombedProtectedBuilder) (hcombing : LocalAnnulusCombing)
    (ω : Environment) (A : ℝ) (n : ℕ)
    (hsize : 3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 ≤ n ^ 3)
    (hbands : ∀ x : Vertex, x ∈ box (0, 0) (2 * (n : ℝ)) → ThreeBandsAt ω A n x)
    (v : Vertex) (hv : v ∈ box (0, 0) (n : ℝ)) (γ : SAW v n) (P : RepairWalk v)
    (hlen : P.1 ≤ n + (defectEdges ω γ).card * boxBudgetSize A n)
    (hsub : defectEdges ω P.2 ⊆ defectEdges ω γ) (e : Edge) (he : e ∈ defectEdges ω P.2) :
    CombedDiskData ω A n v P e :=
  combedDiskData_from_protected_application hcombing actual_combed_band_choice protectedGraph
    actual_combed_central_circle ω A n hsize hbands v hv γ P hlen hsub e he

end Q23.Repair
#print axioms Q23.Repair.combed_disk_application_of_protected
