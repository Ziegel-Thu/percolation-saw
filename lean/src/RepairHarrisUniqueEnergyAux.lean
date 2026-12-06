import RepairHarrisUniqueData
import RepairFiniteSizeAtoms

open MeasureTheory
namespace Q23.RepairPercolation.Harris.EnergyAux

/-- A finite deterministic pattern, using the ORIGINAL physical edge coordinates. -/
private def patternEvent (I : Finset Edge) (a : Edge → Bool) : Set Environment :=
  Set.pi (I : Set Edge) (fun e => {a e})

private theorem force_measurable_outside (I : Finset Edge) (a : Edge → Bool) :
    Measurable[Exploration.coordinateSigma ((I : Set Edge)ᶜ), inferInstance] (forceFinite I a) := by
  classical
  letI : MeasurableSpace Environment := Exploration.coordinateSigma ((I : Set Edge)ᶜ)
  apply measurable_pi_lambda
  intro e
  by_cases he : e ∈ I
  · simpa only [forceFinite, if_pos he] using
      (measurable_const : Measurable (fun _ : Environment => a e))
  · simpa only [forceFinite, if_neg he] using
      (Exploration.coordinate_measurable ((I : Set Edge)ᶜ) e he)

private theorem pattern_supported (I : Finset Edge) (a : Edge → Bool) :
    Exploration.EventSupported (I : Set Edge) (patternEvent I a) := by
  classical
  have heq : patternEvent I a = ⋂ e ∈ I, {ω : Environment | ω e = a e} := by
    ext ω
    simp [patternEvent, Set.mem_pi]
  rw [heq]
  apply Finset.measurableSet_biInter
  intro e he
  exact (Exploration.coordinate_measurable (I : Set Edge) e he)
    (measurableSet_singleton (a e))

private theorem edge_atom_ne_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    edgeMeasure p {b} ≠ 0 := by
  have hpos : 0 < (edgeMeasure p).real {b} := by
    rw [FiniteSize.edge_measure_bool_atom p hp0.le hp1.le b]
    split_ifs <;> linarith
  intro hzero
  have hz : (edgeMeasure p).real {b} = 0 := by
    simp [measureReal_def, hzero]
  exact (ne_of_gt hpos) hz

private theorem pattern_mass_ne_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (I : Finset Edge) (a : Edge → Bool) : percolationMeasure p (patternEvent I a) ≠ 0 := by
  classical
  have heq : percolationMeasure p (patternEvent I a) =
      ∏ e ∈ I, edgeMeasure p {a e} := by
    exact Measure.infinitePi_pi (fun _ : Edge => edgeMeasure p)
      (fun e _ => measurableSet_singleton (a e))
  rw [heq]
  exact Finset.prod_ne_zero_iff.mpr (fun e _ => edge_atom_ne_zero p hp0 hp1 (a e))

/-- On the prescribed pattern the force map is the identity; hence a null
set's force-preimage meets this positive atom only inside the original null set. -/
private theorem pattern_inter_preimage_subset (I : Finset Edge) (a : Edge → Bool)
    (E : Set Environment) : patternEvent I a ∩ forceFinite I a ⁻¹' E ⊆ E := by
  intro ω hω
  have hpattern : ∀ e ∈ I, ω e = a e := by
    simpa [patternEvent, Set.mem_pi] using hω.1
  have hfix : forceFinite I a ω = ω := by
    funext e
    by_cases he : e ∈ I
    · simpa [forceFinite, he] using (hpattern e he).symm
    · simp [forceFinite, he]
  simpa only [Set.mem_preimage, hfix] using hω.2

/-- Finite energy from disjoint coordinate sigma algebras and a positive finite
pattern atom. The forced law is NOT invariant; only null sets pull back to null
sets. AbsolutelyContinuous.mk handles arbitrary null sets via measurable hulls. -/
theorem forceFinite_quasiMeasurePreserving_aux (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (I : Finset Edge) (a : Edge → Bool) :
    Measure.QuasiMeasurePreserving (forceFinite I a) (percolationMeasure p) (percolationMeasure p) := by
  refine ⟨measurable_forceFinite I a, Measure.AbsolutelyContinuous.mk ?_⟩
  intro E hE hnull
  rw [Measure.map_apply (measurable_forceFinite I a) hE]
  have hB : Exploration.EventSupported ((I : Set Edge)ᶜ) (forceFinite I a ⁻¹' E) :=
    (force_measurable_outside I a) hE
  have hC := pattern_supported I a
  have hdis : Disjoint (I : Set Edge) ((I : Set Edge)ᶜ) := by
    apply Set.disjoint_left.mpr
    intro e he hnot
    exact hnot he
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (μ := percolationMeasure p)
    (m := fun e : Edge => (inferInstance : MeasurableSpace Bool).comap (fun ω : Environment => ω e))
    (fun e => (measurable_pi_apply e).comap_le) (percolationMeasure_iIndepFun p).iIndep hdis
  have hprod := (ProbabilityTheory.Indep_iff _ _ _).mp hind
    (patternEvent I a) (forceFinite I a ⁻¹' E) hC hB
  have hz : percolationMeasure p (patternEvent I a ∩ forceFinite I a ⁻¹' E) = 0 :=
    measure_mono_null (pattern_inter_preimage_subset I a E) hnull
  rw [hprod] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pattern_mass_ne_zero p hp0 hp1 I a)

end Q23.RepairPercolation.Harris.EnergyAux
#print axioms Q23.RepairPercolation.Harris.EnergyAux.forceFinite_quasiMeasurePreserving_aux
