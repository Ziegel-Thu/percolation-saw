import FoundationInterfaces

/-! §5 interfaces over the genuine, unconditioned model.  None asserts a theorem.
`softFreeEnergy` is an actual liminf; the mean-limit theorem below must prove
that it is a full limit. `zeroTemperatureFreeEnergy` is the real positive-β infimum. -/
open Filter MeasureTheory
open scoped Topology

namespace Q23

noncomputable def softFreeEnergy (p β : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ => meanSoftLog p n β / (n : ℝ)) atTop

noncomputable def zeroTemperatureFreeEnergy (p : ℝ) : ℝ :=
  sInf (softFreeEnergy p '' Set.Ioi 0)

/-- The quantitative, volume-free estimate (5.3). -/
def SoftConcentrationBound : Prop :=
  ∀ (p β : ℝ), 0 < β → ∀ (v : Vertex) (n : ℕ), 1 ≤ n → ∀ t : ℝ, 0 < t →
    (percolationMeasure p).real
      {ω | |softLog ω v n β - meanSoftLog p n β| > t} ≤
        8 * Real.exp (-(t ^ 2) / (32 * β ^ 2 * (n : ℝ)))

/-- Elementary estimates (5.12), and monotonicity before taking a limit. -/
def SoftMeanEstimates : Prop :=
  (∀ (p β : ℝ), 0 < β → ∀ n : ℕ, 1 ≤ n →
    -β * (n : ℝ) ≤ meanSoftLog p n β ∧
    meanSoftLog p n β ≤ Real.log 4 + ((n : ℝ) - 1) * Real.log 3) ∧
  (∀ (p β₁ β₂ : ℝ), 0 < β₁ → β₁ ≤ β₂ → ∀ n : ℕ,
    meanSoftLog p n β₂ ≤ meanSoftLog p n β₁)

/-- The two-sided split-length estimate (5.6), with an absolute constant. -/
def SoftAlmostSubadditive : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p β : ℝ), 0 < β →
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      meanSoftLog p (n + m) β ≤ meanSoftLog p n β + meanSoftLog p m β +
        C₀ * β * Real.sqrt ((min n m : ℕ) * Real.log ((n : ℝ) + m + 2))

/-- All positive integer q, obtained by a balanced ⌊q/2⌋/⌈q/2⌉ tree (5.13). -/
def SoftBalancedBlocks : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (p β : ℝ), 0 < β →
    ∀ k q : ℕ, 1 ≤ k → 1 ≤ q →
      meanSoftLog p (q * k) β ≤ (q : ℝ) * meanSoftLog p k β +
        C₁ * (q : ℝ) * k * β * Real.sqrt (Real.log ((k : ℝ) + 2) / k)

/-- Both the genuine full mean limit (5.9) and the β-uniform bound (5.10).
The constant is outside ALL p, β and n quantifiers. -/
def SoftMeanLimitData : Prop :=
  (∀ (p β : ℝ), 0 < β →
    Tendsto (fun n : ℕ => meanSoftLog p n β / (n : ℝ))
      atTop (nhds (softFreeEnergy p β))) ∧
  (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (p β : ℝ), 0 < β → ∀ n : ℕ, 1 ≤ n →
    softFreeEnergy p β - C₁ * β * Real.sqrt (Real.log ((n : ℝ) + 2) / n) ≤
      meanSoftLog p n β / (n : ℝ))

/-- Fixed positive temperature, with a single event for every root (5.11). -/
def SoftFixedTemperatureLimit : Prop :=
  ∀ (p β : ℝ), 0 < β → ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex,
    Tendsto (fun n : ℕ => softLog ω v n β / (n : ℝ))
      atTop (nhds (softFreeEnergy p β))

end Q23
