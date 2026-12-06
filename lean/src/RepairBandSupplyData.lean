import RepairBandData

open Filter MeasureTheory
namespace Q23.Repair

/-- The deterministic extra-radius bound used in Lemma 4.1. -/
noncomputable def bandExtraRadius (C : ℝ) (n : ℕ) : ℕ :=
  ⌈C * (Real.log ((n : ℝ) + 2)) ^ 2⌉₊

/-- ONE event supplies true physical bands for all centers, continuous inner
radii and all admissible circle/rail counts. Only the local common event is
probabilistically union-bounded; no union over paths or real H is taken. -/
def UniformBandSupplyAt (ω : Environment) (C B₀ : ℝ) (n : ℕ) : Prop :=
  ∀ x : Vertex, x ∈ box (0, 0) (2 * (n : ℝ)) →
    ∀ H : ℝ, 0 ≤ H → H ≤ (n : ℝ) →
      ∀ m q : ℕ, 2 ≤ m → 2 ≤ q →
        ((m + q : ℕ) : ℝ) ≤ B₀ * Real.log ((n : ℝ) + 2) →
          ∃ B : PhysicalBand m q, B.isOpen ω ∧
            geometricBox (latticePoint x) H ⊆ B.annulus.hole ∧
            B.annulus.outer.closedDisk ⊆
              geometricBox (latticePoint x) (H + (bandExtraRadius C n : ℝ))

end Q23.Repair
