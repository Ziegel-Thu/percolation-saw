import RepairFiniteSizeData

open MeasureTheory
open scoped BigOperators
namespace Q23.RepairPercolation.FiniteSize

private theorem coordinateSigma_mono {I J : Set Edge} (h : I ⊆ J) :
    Exploration.coordinateSigma I ≤ Exploration.coordinateSigma J := by
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  exact le_iSup_of_le e (le_iSup_of_le (h he) le_rfl)

private theorem eventSupport_mono {I J : Set Edge} {E : Set Environment}
    (h : I ⊆ J) (hE : Exploration.EventSupported I E) : Exploration.EventSupported J E :=
  (coordinateSigma_mono h) E hE

private theorem coordinateSigma_le_full (I : Set Edge) :
    Exploration.coordinateSigma I ≤ (inferInstance : MeasurableSpace Environment) := by
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  exact (measurable_pi_apply (X := fun _ : Edge => Bool) e).comap_le

/-- Edges in the outer remainder cannot be S-internal. -/
private theorem remainder_internal_subset_cut (n : ℕ) (S : Finset Vertex) :
    innerEdges ((outerBox n \ S : Finset Vertex) : Set Vertex) ⊆ outerCutEdges n S := by
  intro e he
  constructor
  · intro v hv
    exact (Finset.mem_sdiff.mp (he v hv)).1
  · intro heS
    obtain ⟨a, b, _, hab⟩ := e.property
    have ha : a ∈ e.val := by rw [hab]; simp
    exact (Finset.mem_sdiff.mp (he a ha)).2 (heS a ha)

/-- Each fixed crossing bond is seen in the external cut σ-field. -/
private theorem crossing_open_supported (n : ℕ) (S : Finset Vertex) (x y : Vertex)
    (hxS : x ∈ S) (hx : x ∈ outerBox n) (hy : y ∈ outerBox n) (hyS : y ∉ S) :
    Exploration.EventSupported (outerCutEdges n S) {ω | openAdj ω x y} := by
  classical
  by_cases hxy : latticeAdj x y
  · let e := edgeOfAdjacent x y hxy
    have he : e ∈ outerCutEdges n S := by
      constructor
      · change ∀ z ∈ s(x, y), z ∈ outerBox n
        exact Sym2.forall_mem_pair.mpr ⟨hx, hy⟩
      · intro heS
        apply hyS
        apply heS y
        change y ∈ s(x, y)
        exact Sym2.mem_mk_right x y
    have heq : {ω : Environment | openAdj ω x y} = {ω : Environment | ω e = true} := by
      ext ω
      simp [openAdj, hxy, e]
    rw [heq]
    exact (Exploration.coordinate_measurable _ e he) (measurableSet_singleton true)
  · have heq : {ω : Environment | openAdj ω x y} = ∅ := by
      ext ω
      simp [openAdj, hxy]
    rw [heq]
    exact @MeasurableSet.empty Environment (Exploration.coordinateSigma (outerCutEdges n S))

private theorem innerBox_subset_outerBox (n : ℕ) : innerBox n ⊆ outerBox n := by
  intro x hx
  have hx' : x ∈ box (0, 0) (n : ℝ) := (mem_originBoxVertices n x).1 hx
  apply (mem_originBoxVertices (n + 1) x).2
  simp only [box, Set.mem_setOf_eq, Int.cast_zero, sub_zero] at hx' ⊢
  constructor <;> push_cast <;> linarith [hx'.1, hx'.2]

/-- The new external cut event observes NO S-internal edge. Reuse the existing
finite-coordinate support criterion and genuine restricted-connectivity support. -/
theorem outer_cut_event_supported_of_children
    (hrestricted : RestrictedSupportLaw) (hchar : CutCharacterizationLaw) :
    OuterCutSupportLaw := by
  classical
  intro n S hS
  rw [hchar n S hS]
  let I := outerCutEdges n S
  letI : MeasurableSpace Environment := Exploration.coordinateSigma I
  have hclosed : MeasurableSet {ω : Environment |
      ∀ x ∈ S, ∀ y ∈ outerBox n, y ∉ S → ¬ openAdj ω x y} := by
    have heq : {ω : Environment | ∀ x ∈ S, ∀ y ∈ outerBox n,
        y ∉ S → ¬ openAdj ω x y} =
        ⋂ x ∈ S, ⋂ y ∈ outerBox n, ⋂ _ : y ∉ S, {ω | ¬ openAdj ω x y} := by
      ext ω
      simp
    rw [heq]
    apply Finset.measurableSet_biInter
    intro x hx
    apply Finset.measurableSet_biInter
    intro y hy
    apply MeasurableSet.iInter
    intro hyS
    exact (crossing_open_supported n S x y hx ((innerBox_subset_outerBox n) (hS hx)) hy hyS).compl
  have hout : MeasurableSet {ω : Environment |
      ∀ y ∈ outerBox n, y ∉ S → ∃ z ∈ outerShell n,
        ω ∈ RestrictedConnection (outerBox n \ S) y z} := by
    have heq : {ω : Environment | ∀ y ∈ outerBox n, y ∉ S → ∃ z ∈ outerShell n,
        ω ∈ RestrictedConnection (outerBox n \ S) y z} =
        ⋂ y ∈ outerBox n, ⋂ _ : y ∉ S, ⋃ z ∈ outerShell n,
          RestrictedConnection (outerBox n \ S) y z := by
      ext ω
      simp
    rw [heq]
    apply Finset.measurableSet_biInter
    intro y hy
    apply MeasurableSet.iInter
    intro hyS
    apply Finset.measurableSet_biUnion
    intro z hz
    exact eventSupport_mono (remainder_internal_subset_cut n S)
      (hrestricted (outerBox n \ S) y z)
  change MeasurableSet ({ω : Environment | ∀ x ∈ S, ∀ y ∈ outerBox n,
      y ∉ S → ¬ openAdj ω x y} ∩
    {ω : Environment | ∀ y ∈ outerBox n, y ∉ S → ∃ z ∈ outerShell n,
      ω ∈ RestrictedConnection (outerBox n \ S) y z})
  exact hclosed.inter hout

/-- Only an application of already-proved independent product coordinates. -/
theorem restricted_outer_cut_factor_of_support
    (hrestricted : RestrictedSupportLaw) (hcut : OuterCutSupportLaw) :
    RestrictedCutFactorLaw := by
  intro n S x hS p
  let I := innerEdges (S : Set Vertex)
  let J := outerCutEdges n S
  have hIJ : Disjoint I J := by
    exact Set.disjoint_left.mpr (fun e heI heJ => heJ.2 heI)
  have hE := hrestricted S (0, 0) x
  have hF := hcut n S hS
  have hi := ProbabilityTheory.indep_iSup_of_disjoint
    (μ := percolationMeasure p)
    (m := fun e : Edge => (inferInstance : MeasurableSpace Bool).comap (fun ω : Environment => ω e))
    (fun e => (measurable_pi_apply e).comap_le) (percolationMeasure_iIndepFun p).iIndep hIJ
  have hfactor := (ProbabilityTheory.Indep_iff _ _ _).mp hi
    (RestrictedConnection S (0, 0) x) (outerCutEvent n S) hE hF
  simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hfactor

/-- Finite fibers of the actual NEW outerCut, not the old root cluster. -/
theorem outer_cut_partition_inter_mass_of_children
    (hsubset : CutSubsetLaw) (hroot : CutRootLaw) (hcut : OuterCutSupportLaw) :
    CutInterPartitionLaw := by
  classical
  intro n p E hE
  let T := admissibleCuts n
  let F : Finset Vertex → Set Environment := fun S => E ∩ outerCutEvent n S
  have hmeas : ∀ S ∈ T, MeasurableSet (F S) := by
    intro S hST
    have hS : S ⊆ innerBox n := Finset.mem_powerset.mp (Finset.mem_filter.mp hST).1
    exact hE.inter ((coordinateSigma_le_full (outerCutEdges n S)) _ (hcut n S hS))
  have hd : Set.PairwiseDisjoint (T : Set (Finset Vertex)) F := by
    intro S hS U hU hne
    apply Set.disjoint_left.mpr
    intro ω hωS hωU
    apply hne
    exact hωS.2.symm.trans hωU.2
  have hunion : (⋃ S ∈ T, F S) = E ∩ (boxHit n (0, 0))ᶜ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨S, hST, hωE, hωS⟩
      refine ⟨hωE, ?_⟩
      apply (hroot n ω).1
      rw [hωS]
      exact (Finset.mem_filter.mp hST).2
    · rintro ⟨hωE, hnot⟩
      refine ⟨outerCut n ω, ?_, hωE, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsubset n ω), (hroot n ω).2 hnot⟩
  calc
    (∑ S ∈ admissibleCuts n, (percolationMeasure p).real (E ∩ outerCutEvent n S)) =
        (percolationMeasure p).real (⋃ S ∈ T, F S) := by
          exact (measureReal_biUnion_finset hd hmeas).symm
    _ = (percolationMeasure p).real (E ∩ (boxHit n (0, 0))ᶜ) := by rw [hunion]

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.outer_cut_event_supported_of_children
#print axioms Q23.RepairPercolation.FiniteSize.restricted_outer_cut_factor_of_support
#print axioms Q23.RepairPercolation.FiniteSize.outer_cut_partition_inter_mass_of_children
