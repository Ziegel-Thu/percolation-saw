import RepairDuality

namespace Q23.RepairPercolation

open MeasureTheory

/-- At a dual edge, read the complementary bit on its unique crossing edge. -/
noncomputable def dualEnvironment (ω : Environment) : Environment :=
  fun d => !(ω (dualEdgeEquiv.symm d))

/-- Crossing-edge reindexing and complementation give a measurable equivalence. -/
noncomputable def dualEnvironmentEquiv : Environment ≃ᵐ Environment where
  toFun := dualEnvironment
  invFun ω := fun e => !(ω (dualEdgeEquiv e))
  left_inv := by
    intro ω
    funext e
    simp [dualEnvironment]
  right_inv := by
    intro ω
    funext e
    simp [dualEnvironment]
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro e
    exact (measurable_of_countable Bool.not).comp (measurable_pi_apply (dualEdgeEquiv.symm e))
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro e
    exact (measurable_of_countable Bool.not).comp (measurable_pi_apply (dualEdgeEquiv e))

/-- One Bernoulli edge bit becomes Bernoulli(1-p) under Bool complementation. -/
theorem edgeMeasure_map_not (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (edgeMeasure p).map Bool.not = edgeMeasure (1 - p) := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have hq : 1 - p ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith
  have hparam : probabilityParameter (1-p) = unitInterval.symm (probabilityParameter p) := by
    apply Subtype.ext
    simp only [unitInterval.coe_symm_eq, probabilityParameter_coe hp, probabilityParameter_coe hq]
  unfold edgeMeasure
  rw [ProbabilityTheory.map_bernoulliMeasure, hparam]
  simp [ProbabilityTheory.bernoulliMeasure_def, add_comm]

/-- The full independent product law transforms by reindexing and bitwise not. -/
theorem dualEnvironment_map (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (percolationMeasure p).map dualEnvironment = percolationMeasure (1-p) := by
  let flip : Environment → Environment := fun ω e => !(ω e)
  let reindex : Environment → Environment := fun ω e => ω (dualEdgeEquiv.symm e)
  have hmflip : Measurable flip := by
    exact measurable_pi_iff.mpr (fun e => (measurable_of_countable Bool.not).comp (measurable_pi_apply e))
  have hmreindex : Measurable reindex := by
    exact measurable_pi_iff.mpr (fun e => measurable_pi_apply (dualEdgeEquiv.symm e))
  have hf : (percolationMeasure p).map flip = percolationMeasure (1-p) := by
    unfold percolationMeasure flip
    rw [Measure.infinitePi_map_pi (fun _ : Edge => edgeMeasure p)
      (fun _ => measurable_of_countable Bool.not)]
    simp only [edgeMeasure_map_not p hp0 hp1]
  have hr : (percolationMeasure (1-p)).map reindex = percolationMeasure (1-p) := by
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Edge => edgeMeasure (1-p)) dualEdgeEquiv.symm.injective
  calc
    (percolationMeasure p).map dualEnvironment =
        ((percolationMeasure p).map flip).map reindex := by
      rw [Measure.map_map hmreindex hmflip]
      rfl
    _ = percolationMeasure (1-p) := by rw [hf, hr]

/-- A dual edge is open in the transformed environment iff its crossing is closed. -/
theorem closed_edge_iff (ω : Environment) (d : Edge) :
    (∃ e : Edge, ω e = false ∧ dualEdge e = d) ↔ dualEnvironment ω d = true := by
  constructor
  · rintro ⟨e, he, rfl⟩
    change Bool.not (ω (dualEdgeEquiv.symm (dualEdgeEquiv e))) = true
    simp [he]
  · intro h
    refine ⟨dualEdgeEquiv.symm d, ?_, dualEdgeEquiv.apply_symm_apply d⟩
    simpa [dualEnvironment] using h

theorem dual_walk_iff (ω : Environment) {x : Vertex} {n : ℕ} (γ : SAW x n) :
    isClosedDualWalk ω γ ↔ isOpenWalk (dualEnvironment ω) γ := by
  simp only [isClosedDualWalk, isOpenWalk, closed_edge_iff]

end Q23.RepairPercolation

#print axioms Q23.RepairPercolation.dualEnvironment_map
