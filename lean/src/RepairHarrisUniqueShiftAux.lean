import RepairTranslation
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! Finite-cylinder ingredients for shift ergodicity of the actual iid edge
measure. These statements concern the unconditioned product law from `Defs`.
They make no assertion that a shift-invariant event is a tail event. -/

open Set MeasureTheory ProbabilityTheory
open scoped symmDiff ENNReal

namespace Q23.RepairPercolation.Harris

/-- Every measurable event of the edge product is approximable in measure by a
measurable event depending on finitely many actual edge coordinates. -/
theorem finite_cylinder_approximation (p : ℝ) (A : Set Environment)
    (hm : MeasurableSet A) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset Edge) (B : Set (S → Bool)), MeasurableSet B ∧
      (percolationMeasure p).real (A ∆ cylinder S B) < ε := by
  have hring : IsSetRing (measurableCylinders (fun _ : Edge => Bool)) :=
    ⟨empty_mem_measurableCylinders _,
      fun _ _ hs ht => union_mem_measurableCylinders hs ht,
      fun _ _ hs ht => sdiff_mem_measurableCylinders hs ht⟩
  have hcover : ∃ D : Set (Set Environment), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : Edge => Bool) ∧
      percolationMeasure p (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, ?_⟩
    · exact Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _)
    · simp
  obtain ⟨C, hC, happ⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := percolationMeasure p) hring hcover
    (generateFrom_measurableCylinders (α := fun _ : Edge => Bool)).symm
    hm (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨S, B, hB, rfl⟩ := (mem_measurableCylinders C).mp hC
  refine ⟨S, B, hB, ?_⟩
  rw [symmDiff_comm]
  exact ENNReal.toReal_lt_of_lt_ofReal happ

/-- Sum of the first coordinates of the two endpoints. It is well-defined on
unoriented edges because interchanging the endpoints preserves the sum. -/
private def edgeFirstSum (e : Edge) : ℤ :=
  Sym2.lift ⟨fun x y : Vertex => x.1 + y.1, fun x y => add_comm x.1 y.1⟩ e.val

private theorem edgeFirstSum_translate (z : Vertex) (e : Edge) :
    edgeFirstSum (RepairTranslation.edge_translation z e) =
      edgeFirstSum e + 2 * z.1 := by
  rcases e with ⟨e, x, y, hxy, rfl⟩
  change (x + z).1 + (y + z).1 = x.1 + y.1 + 2 * z.1
  simp only [Prod.fst_add]
  ring

/-- A finite set of unoriented lattice edges can be translated off itself. -/
theorem exists_disjoint_translate_edges (S : Finset Edge) :
    ∃ z : Vertex, Disjoint S (S.image (RepairTranslation.edge_translation z)) := by
  classical
  let M : ℕ := S.sup (fun e => (edgeFirstSum e).natAbs)
  have hbound (e : Edge) (he : e ∈ S) : |edgeFirstSum e| ≤ (M : ℤ) := by
    have hn : (edgeFirstSum e).natAbs ≤ M :=
      Finset.le_sup (f := fun e => (edgeFirstSum e).natAbs) he
    have hz : ((edgeFirstSum e).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hn
    simpa only [Int.natCast_natAbs] using hz
  refine ⟨((M : ℤ) + 1, 0), Finset.disjoint_left.mpr ?_⟩
  intro e he himage
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp himage
  have he' := (abs_le.mp (hbound _ he)).2
  have hf' := (abs_le.mp (hbound f hf)).1
  rw [edgeFirstSum_translate] at he'
  change edgeFirstSum f + 2 * ((M : ℤ) + 1) ≤ (M : ℤ) at he'
  omega

/-- The product law is unchanged under the actual lattice translation. -/
theorem shift_event_measure (p : ℝ) (z : Vertex) (C : Set Environment) :
    percolationMeasure p (RepairTranslation.translateEnvironment z ⁻¹' C) =
      percolationMeasure p C := by
  calc
    percolationMeasure p (RepairTranslation.translateEnvironment z ⁻¹' C) =
        ((percolationMeasure p).map (RepairTranslation.translateEnvironment z)) C :=
      ((RepairTranslation.translateEnvironmentEquiv z).measurableEmbedding.map_apply
        (percolationMeasure p) C).symm
    _ = percolationMeasure p C := by
      rw [(RepairTranslation.translate_measurePreserving p z).map_eq]

/-- Cylinder events on disjoint translated edge supports are independent. -/
theorem cylinder_translate_independent (p : ℝ) (S : Finset Edge)
    (B : Set (S → Bool)) (hB : MeasurableSet B) (z : Vertex)
    (hdis : Disjoint S (S.image (RepairTranslation.edge_translation z))) :
    percolationMeasure p
        (cylinder S B ∩ RepairTranslation.translateEnvironment z ⁻¹' cylinder S B) =
      percolationMeasure p (cylinder S B) * percolationMeasure p (cylinder S B) := by
  classical
  let T : Finset Edge := S.image (RepairTranslation.edge_translation z)
  let reindex : (T → Bool) → (S → Bool) := fun x e =>
    x ⟨RepairTranslation.edge_translation z e,
      Finset.mem_image.mpr ⟨e, e.property, rfl⟩⟩
  have hreindex : Measurable reindex := by
    apply measurable_pi_iff.mpr
    intro e
    exact measurable_pi_apply _
  have hvec := iIndepFun.indepFun_finset S T hdis
    (percolationMeasure_iIndepFun p) (fun e => measurable_pi_apply e)
  have hcomp := hvec.comp (φ := id) (ψ := reindex) measurable_id hreindex
  have hfactor := hcomp.measure_inter_preimage_eq_mul B B hB hB
  change percolationMeasure p
      (cylinder S B ∩ RepairTranslation.translateEnvironment z ⁻¹' cylinder S B) =
    percolationMeasure p (cylinder S B) *
      percolationMeasure p (RepairTranslation.translateEnvironment z ⁻¹' cylinder S B)
    at hfactor
  rw [shift_event_measure] at hfactor
  exact hfactor

/-- Replacing an invariant event by an independent cylinder and its translate
costs at most four times the symmetric-difference error. -/
theorem invariant_event_square_error (p : ℝ) (A C : Set Environment)
    (hm : MeasurableSet A) (hc : MeasurableSet C) (z : Vertex)
    (hi : RepairTranslation.translateEnvironment z ⁻¹' A = A)
    (hind : percolationMeasure p
      (C ∩ RepairTranslation.translateEnvironment z ⁻¹' C) =
        percolationMeasure p C * percolationMeasure p C) :
    (percolationMeasure p).real A - ((percolationMeasure p).real A)^2 ≤
      4 * (percolationMeasure p).real (A ∆ C) := by
  let T := RepairTranslation.translateEnvironment z ⁻¹' C
  have ht : MeasurableSet T :=
    hc.preimage (RepairTranslation.translate_measurePreserving p z).measurable
  have herrorT : (percolationMeasure p).real (A ∆ T) =
      (percolationMeasure p).real (A ∆ C) := by
    have hset : RepairTranslation.translateEnvironment z ⁻¹' (A ∆ C) = A ∆ T := by
      rw [preimage_symmDiff, hi]
    change (percolationMeasure p (A ∆ T)).toReal =
      (percolationMeasure p (A ∆ C)).toReal
    rw [← hset, shift_event_measure]
  have hsubset : A ∆ (C ∩ T) ⊆ (A ∆ C) ∪ (A ∆ T) := by
    intro ω hω
    simp only [mem_symmDiff, mem_inter_iff, mem_union] at *
    tauto
  have hdiff : (percolationMeasure p).real A - (percolationMeasure p).real (C ∩ T) ≤
      (percolationMeasure p).real (A ∆ (C ∩ T)) :=
    MeasuredSets.real_sub_real_le_dist ⟨A, hm⟩ ⟨C ∩ T, hc.inter ht⟩
  have hprod : (percolationMeasure p).real (C ∩ T) =
      ((percolationMeasure p).real C)^2 := by
    change (percolationMeasure p (C ∩ T)).toReal =
      ((percolationMeasure p C).toReal)^2
    rw [hind, ENNReal.toReal_mul, pow_two]
  have hint : (percolationMeasure p).real A - ((percolationMeasure p).real C)^2 ≤
      2 * (percolationMeasure p).real (A ∆ C) := by
    calc
      _ = (percolationMeasure p).real A - (percolationMeasure p).real (C ∩ T) := by
        rw [hprod]
      _ ≤ (percolationMeasure p).real (A ∆ (C ∩ T)) := hdiff
      _ ≤ (percolationMeasure p).real ((A ∆ C) ∪ (A ∆ T)) :=
        measureReal_mono hsubset
      _ ≤ (percolationMeasure p).real (A ∆ C) +
          (percolationMeasure p).real (A ∆ T) := measureReal_union_le _ _
      _ = 2 * (percolationMeasure p).real (A ∆ C) := by rw [herrorT]; ring
  have hca : (percolationMeasure p).real C - (percolationMeasure p).real A ≤
      (percolationMeasure p).real (A ∆ C) := by
    have h := MeasuredSets.real_sub_real_le_dist
      (μ := percolationMeasure p) ⟨C, hc⟩ ⟨A, hm⟩
    change (percolationMeasure p).real C - (percolationMeasure p).real A ≤
      (percolationMeasure p).real (C ∆ A) at h
    rwa [symmDiff_comm C A] at h
  have ha0 : 0 ≤ (percolationMeasure p).real A := measureReal_nonneg
  have hc0 : 0 ≤ (percolationMeasure p).real C := measureReal_nonneg
  have ha1 : (percolationMeasure p).real A ≤ 1 := measureReal_le_one
  have hc1 : (percolationMeasure p).real C ≤ 1 := measureReal_le_one
  have hδ0 : 0 ≤ (percolationMeasure p).real (A ∆ C) := measureReal_nonneg
  have hmul₁ := mul_le_mul_of_nonneg_right hca (add_nonneg hc0 ha0)
  have hmul₂ := mul_le_mul_of_nonneg_left (add_le_add hc1 ha1) hδ0
  nlinarith

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.finite_cylinder_approximation
#print axioms Q23.RepairPercolation.Harris.exists_disjoint_translate_edges
#print axioms Q23.RepairPercolation.Harris.cylinder_translate_independent
#print axioms Q23.RepairPercolation.Harris.invariant_event_square_error
