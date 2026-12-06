import RepairHarrisUniqueShiftAux

open Set MeasureTheory
open scoped symmDiff ENNReal

namespace Q23.RepairPercolation.Harris

/-- Approximation by finite cylinders, separated by a lattice translation,
forces every measurable shift-invariant event to have idempotent probability. -/
theorem translation_invariant_measure_idempotent (p : ℝ) (A : Set Environment)
    (hm : MeasurableSet A)
    (hi : ∀ z : Vertex, RepairTranslation.translateEnvironment z ⁻¹' A = A) :
    ((percolationMeasure p).real A)^2 = (percolationMeasure p).real A := by
  have ha0 : 0 ≤ (percolationMeasure p).real A := measureReal_nonneg
  have ha1 : (percolationMeasure p).real A ≤ 1 := measureReal_le_one
  apply le_antisymm
  · nlinarith
  · by_contra hn
    have hpos : 0 < (percolationMeasure p).real A -
        ((percolationMeasure p).real A)^2 := by linarith
    obtain ⟨S, B, hB, happ⟩ := finite_cylinder_approximation p A hm
      (((percolationMeasure p).real A - ((percolationMeasure p).real A)^2) / 8)
      (by positivity)
    obtain ⟨z, hdis⟩ := exists_disjoint_translate_edges S
    have herr := invariant_event_square_error p A (cylinder S B) hm hB.cylinder
      z (hi z) (cylinder_translate_independent p S B hB z hdis)
    linarith

/-- Shift ergodicity of the actual iid edge product, proved by finite-cylinder
approximation and translating finite supports apart. No root-tail claim. -/
theorem translation_invariant_zero_or_ae (p : ℝ) (A : Set Environment)
    (hm : MeasurableSet A)
    (hi : ∀ z : Vertex, Q23.RepairTranslation.translateEnvironment z ⁻¹' A = A) :
    percolationMeasure p A = 0 ∨ ∀ᵐ ω ∂percolationMeasure p, ω ∈ A := by
  have hid := translation_invariant_measure_idempotent p A hm hi
  have hmul : (percolationMeasure p).real A *
      ((percolationMeasure p).real A - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hmul with hzero | hone
  · left
    exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top _ _)
  · right
    have hreal : (percolationMeasure p).real A = 1 := by linarith
    have hmeasure : percolationMeasure p A = 1 := by
      calc
        percolationMeasure p A = ENNReal.ofReal ((percolationMeasure p).real A) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ = 1 := by rw [hreal, ENNReal.ofReal_one]
    rw [ae_iff]
    change percolationMeasure p Aᶜ = 0
    rw [prob_compl_eq_one_sub hm, hmeasure, tsub_self]

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.translation_invariant_measure_idempotent
#print axioms Q23.RepairPercolation.Harris.translation_invariant_zero_or_ae
