import Defs

/-!
# Candidate interface types for top-level review — NOT frozen theorem declarations

This module only defines propositions over the actual square-lattice model.
There are no asserted repair/cooling/hard-limit theorems, no `sorry`, and no new axioms.
The top-level owner will decide the final signatures and write the combination
before dispatching proof work. See the foundation outbox for the proposed statements.
-/

open Filter MeasureTheory
open scoped Topology

namespace Q23

/-- Actual same-root repair data needed at one scale in §6, (6.1)–(6.2).
The function is total; its constraints concern only inputs with exactly k defects.
The fiber is counted at a fixed original n, v, k, and a fixed variable-length output. -/
def LowDefectRepairAt (ω : Environment) (v : Vertex) (C : ℝ) (n k : ℕ) : Prop :=
  ∃ Φ : SAW v n → RepairWalk v,
    (∀ γ : SAW v n, (defectEdges ω γ).card = k →
      isOpenWalk ω (Φ γ).2 ∧
      |((Φ γ).1 : ℝ) - (n : ℝ)| ≤ C * (k : ℝ) * (logScale n) ^ 4) ∧
    (∀ η : RepairWalk v,
      ((repairFiber ω n v k Φ η).card : ℝ) ≤
        Real.exp (C * (k : ℝ) * (logScale n) ^ 4)) ∧
    (k = 0 → ∀ γ : SAW v n, (defectEdges ω γ).card = k → Φ γ = ⟨n, γ⟩)

/-- Root-specific finite constant and threshold; every sufficiently large length
is covered, and only the low-defect range used in §6 is required. -/
def RootLowDefectRepair (ω : Environment) (v : Vertex) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, k ≤ hardDefectCutoff n → LowDefectRepairAt ω v C n k

/-- A separate faithful geometric target retains original-defect edit support,
absolute length deviation, the exponential fiber bound and the zero-defect identity.
This is stronger than the low-defect interface consumed in §6. -/
def GeometricRepairAt (ω : Environment) (A C : ℝ) (n : ℕ) (v : Vertex) : Prop :=
  ∃ Φ : SAW v n → RepairWalk v,
    (∀ γ : SAW v n,
      isOpenWalk ω (Φ γ).2 ∧
      (∀ e ∈ repairWalkDiff γ (Φ γ), e ∈ repairSupport A n (defectEdges ω γ)) ∧
      |((Φ γ).1 : ℝ) - (n : ℝ)| ≤
        C * ((defectEdges ω γ).card : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 ∧
      ((defectEdges ω γ).card = 0 → Φ γ = ⟨n, γ⟩)) ∧
    (∀ (k : ℕ) (η : RepairWalk v),
      ((repairFiber ω n v k Φ η).card : ℝ) ≤
        Real.exp (C * (k : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4))

/-- Full-sequence cooling for a fixed actual environment and root. -/
def RootCoolingLimit (ω : Environment) (v : Vertex) (F : ℝ) : Prop :=
  Tendsto (fun n : ℕ => softLog ω v n (coolingBeta n) / (n : ℝ)) atTop (nhds F)

/-- Both ordinary full-sequence limits, not a limsup or a subsequence. -/
def RootHardLimit (ω : Environment) (v : Vertex) (F : ℝ) : Prop :=
  Tendsto (hardLogRate ω v) atTop (nhds F) ∧
  Tendsto (hardRootRate ω v) atTop (nhds (Real.exp F))

namespace Draft

/-- Candidate `Repair.sparseRepair_ae`: the direct interface needed by Hard. -/
def SparseRepairStatement (p : ℝ) : Prop :=
  ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex,
    inInfiniteCluster ω v → RootLowDefectRepair ω v

/-- Candidate geometric strengthening (Theorem 1.2); deterministic constants
are chosen before the environment and scale threshold. -/
def GeometricRepairStatement (p : ℝ) : Prop :=
  ∃ A C : ℝ, 0 < A ∧ 1 ≤ C ∧
    ∀ᵐ ω ∂percolationMeasure p, ∀ᶠ n : ℕ in atTop, ∀ v : Vertex,
      v ∈ box (0, 0) (n : ℝ) → inInfiniteCluster ω v → GeometricRepairAt ω A C n v

/-- Candidate `Soft.coolingLimit_ae`: deterministic F before the a.e. environment;
one event works simultaneously for ALL lattice roots, not just infinite-cluster roots. -/
def CoolingStatement (p : ℝ) : Prop :=
  ∃ F : ℝ, F ∈ Set.Icc 0 (Real.log 3) ∧
    ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex, RootCoolingLimit ω v F

/-- Candidate `Hard.hardLimit_of_repair_cooling`: no probability input;
only real path repair, root infinitude and the cooling limit are assumptions. -/
def HardTransferStatement : Prop :=
  ∀ (ω : Environment) (v : Vertex) (F : ℝ),
    inInfiniteCluster ω v → RootLowDefectRepair ω v → RootCoolingLimit ω v F →
    RootHardLimit ω v F

/-- Candidate Theorem 1.1. The fixed p is quantified outside the a.e. statement,
and both required limits hold on one event simultaneously at every infinite root. -/
def MainStatement : Prop :=
  ∀ p : ℝ, 1 / 2 < p → p < 1 →
    ∃ μ : ℝ, μ ∈ Set.Icc 1 3 ∧
      ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex, inInfiniteCluster ω v →
        Tendsto (hardLogRate ω v) atTop (nhds (Real.log μ)) ∧
        Tendsto (hardRootRate ω v) atTop (nhds μ)

end Draft
end Q23

#print axioms Q23.RootLowDefectRepair
#print axioms Q23.GeometricRepairAt
#print axioms Q23.Draft.SparseRepairStatement
#print axioms Q23.Draft.CoolingStatement
#print axioms Q23.Draft.HardTransferStatement
#print axioms Q23.Draft.MainStatement
