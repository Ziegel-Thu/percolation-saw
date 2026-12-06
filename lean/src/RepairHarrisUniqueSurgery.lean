import RepairHarrisUniqueExterior
import RepairHarrisUniqueEnergy
import RepairHarrisUniqueTrifurcationMeanAux
import RepairHarrisSurgeryForce
import RepairHarrisSurgeryAttach
import RepairHarrisSurgeryDiamondFan

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

/-!
The remaining deterministic leaf must use a variable branch vertex. A fixed
origin fan is false even in diamond 2: the boundary points (2,0), (1,1), (0,2)
are separated from the origin by the two vertices (1,0), (0,1). The intended
finite-tree surgery chooses an interior branch vertex, closes other internal
edges, and preserves the original exterior components. The already-proved
translation invariance of the law then transfers positivity to the origin.
-/

/-- Pure deterministic finite surgery. The two finite edge sets encode the
modified coordinates and their true bits; the branch vertex is not prescribed. -/
theorem three_exterior_finite_surgery (n : ℕ) (hn : 0 < n) (ω : Environment)
    (hω : ω ∈ ThreeExterior n) :
    ∃ I J : Finset Edge, ∃ v : Vertex,
      Trifurcation (forceFinite I (fun e => decide (e ∈ J)) ω) v :=
  three_exterior_finite_surgery_from_ports actual_diamond_surgery_fan
    actual_diamond_surgery_force actual_diamond_surgery_attach n hn ω hω

/-- Countably many finite forcing masks and roots suffice for the probability
argument. There is no uncountable intersection over all edge assignments and
no measurable choice of a surgery or branch vertex. -/
theorem trifurcation_positive_of_finite_surgeries
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (E : Set Environment) (hE : percolationMeasure p E ≠ 0)
    (hsurgery : ∀ ω ∈ E, ∃ I J : Finset Edge, ∃ v : Vertex,
      Trifurcation (forceFinite I (fun e => decide (e ∈ J)) ω) v) :
    percolationMeasure p {ω | Trifurcation ω (0, 0)} ≠ 0 := by
  intro hzero
  have hall : ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex, ¬ Trifurcation ω v := by
    apply ae_all_iff.mpr
    intro v
    have hvzero : percolationMeasure p {ω | Trifurcation ω v} = 0 :=
      (trifurcation_measure_translation p v).trans hzero
    exact ae_iff.mpr (by simpa only [not_not] using hvzero)
  have hforced : ∀ᵐ ω ∂percolationMeasure p, ∀ I J : Finset Edge, ∀ v : Vertex,
      ¬ Trifurcation (forceFinite I (fun e => decide (e ∈ J)) ω) v := by
    apply ae_all_iff.mpr
    intro I
    apply ae_all_iff.mpr
    intro J
    exact (forceFinite_quasiMeasurePreserving p hp0 hp1 I
      (fun e => decide (e ∈ J))).ae hall
  have hnotE : ∀ᵐ ω ∂percolationMeasure p, ω ∉ E := hforced.mono fun ω hω => by
    intro hωE
    obtain ⟨I, J, v, htrifurcation⟩ := hsurgery ω hωE
    exact hω I J v htrifurcation
  apply hE
  simpa only [not_not, Set.setOf_mem_eq] using (ae_iff.mp hnotE)

/-- Finite surgery at an arbitrary branch vertex, followed by stationarity,
gives the original positive-probability encounter event at the origin. -/
theorem trifurcation_positive_of_three_exterior (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) (hn : 0 < n) (he : percolationMeasure p (ThreeExterior n) ≠ 0) :
    percolationMeasure p {ω | Trifurcation ω (0, 0)} ≠ 0 := by
  exact trifurcation_positive_of_finite_surgeries p hp0 hp1 (ThreeExterior n) he
    (fun ω hω => three_exterior_finite_surgery n hn ω hω)

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.trifurcation_positive_of_finite_surgeries
#print axioms Q23.RepairPercolation.Harris.trifurcation_positive_of_three_exterior
