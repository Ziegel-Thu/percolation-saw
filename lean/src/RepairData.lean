import FoundationInterfaces

/-! Faithful intermediate statements for Theorem 1.2, §§4.3–4.4.
These are propositions over the actual model, not added axioms. -/
open Filter MeasureTheory

namespace Q23
namespace Repair

/-- A map with the original-defect support and absolute length control.
The integer M bounds the size of one editable box. -/
def SupportedMap (ω : Environment) (A : ℝ) (n M : ℕ) (v : Vertex)
    (Φ : SAW v n → RepairWalk v) : Prop :=
  ∀ γ, isOpenWalk ω (Φ γ).2 ∧
    (∀ e ∈ repairWalkDiff γ (Φ γ), e ∈ repairSupport A n (defectEdges ω γ)) ∧
    |((Φ γ).1 : ℝ) - (n : ℝ)| ≤ ((defectEdges ω γ).card * M : ℕ) ∧
    ((defectEdges ω γ).card = 0 → Φ γ = ⟨n, γ⟩)

/-- The actual finite palettes used in the §4.4 encoding. The union is determined
by K before repair, not by the trajectory of the repair algorithm. -/
def EdgeBudget (A : ℝ) (D n M : ℕ) (v : Vertex) : Prop :=
  ∃ F : Finset Edge, F.card ≤ D * n ^ 2 ∧
    (∀ γ : SAW v n, walkEdges γ ⊆ F) ∧
    ∀ K : Finset Edge, K ⊆ F → ∃ U : Finset Edge,
      (∀ e, e ∈ U ↔ e ∈ repairSupport A n K) ∧ U.card ≤ K.card * M

/-- The one-bad-edge operation (4.2), including removal of the chosen defect,
no creation of closed edges, and preservation of BOTH removed and added edges
outside its fixed original-anchor box. Quantification over current paths permits
iteration even when their lengths and free endpoints change. -/
def SingleEdgeRepair (ω : Environment) (A : ℝ) (n M : ℕ) : Prop :=
  ∀ (v : Vertex), v ∈ box (0, 0) (n : ℝ) → inInfiniteCluster ω v →
  ∀ (γ : SAW v n) (P : RepairWalk v),
    P.1 ≤ n + (defectEdges ω γ).card * M →
    defectEdges ω P.2 ⊆ defectEdges ω γ →
    ∀ e ∈ defectEdges ω P.2, ∃ P' : RepairWalk v,
      defectEdges ω P'.2 ⊆ (defectEdges ω P.2).erase e ∧
      (∀ f ∈ repairWalkDiff P.2 P',
        f ∈ innerEdges (box (edgeAnchor e) (repairRadius A n : ℝ))) ∧
      |(P'.1 : ℝ) - (P.1 : ℝ)| ≤ (M : ℝ)

/-- Fine Theorem 1.2: a common box-size budget and the binomial, rather than
just exponential, fiber estimate. The same Φ works for every defect count. -/
def FineGeometricRepairAt (ω : Environment) (A C : ℝ) (D n : ℕ) (v : Vertex) : Prop :=
  ∃ M : ℕ, (M : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 4 ∧
    ∃ Φ : SAW v n → RepairWalk v, SupportedMap ω A n M v Φ ∧
      ∀ (k : ℕ) (η : RepairWalk v),
        (repairFiber ω n v k Φ η).card ≤ (D * n ^ 2).choose k * 2 ^ (k * M)

/-- Deterministic constants precede the common environment event. -/
def FineGeometricRepairStatement (p : ℝ) : Prop :=
  ∃ (A C : ℝ) (D : ℕ), 0 < A ∧ 1 ≤ C ∧ 1 ≤ D ∧
    ∀ᵐ ω ∂percolationMeasure p, ∀ᶠ n : ℕ in atTop,
      ∀ v : Vertex, v ∈ box (0, 0) (n : ℝ) → inInfiniteCluster ω v →
        FineGeometricRepairAt ω A C D n v

end Repair
end Q23
