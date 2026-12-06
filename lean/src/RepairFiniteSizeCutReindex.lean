import RepairFiniteSizeData

open MeasureTheory
open scoped BigOperators
namespace Q23.RepairPercolation.FiniteSize

/-- Measurability is supplied by the actual finite box event, including
coordinates outside the box; it is not a probability-derivative assumption. -/
theorem lattice_pivotal_measurable_of_representation
    (hrep : BoxRepresentationLaw) (n : ℕ) (e : Edge) : MeasurableSet (latticePivotal n e) := by
  classical
  have hr : Measurable (restrictBox n) := by
    exact measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  have hf : MeasurableSet (boxFiniteEvent n) := Set.toFinite _ |>.measurableSet
  have hh : MeasurableSet (boxHit n (0, 0)) := by
    rw [hrep n]
    exact hr hf
  have hu (b : Bool) : Measurable (fun ω : Environment => Function.update ω e b) :=
    measurable_update_left
  change MeasurableSet ((fun ω : Environment => Function.update ω e false) ⁻¹'
    (boxHit n (0, 0))ᶜ ∩ (fun ω : Environment => Function.update ω e true) ⁻¹'
    boxHit n (0, 0))
  exact ((hu false) hh.compl).inter ((hu true) hh)

/-- Finite unoriented-edge reindexing on ONE cut, using genuine boundary
inclusion and uniqueness of its S-internal orientation. No probability factor. -/
theorem pivot_one_cut_reindex_of_geometry
    (hpiv : PivotalCutLaw) (hbox : BoundaryBoxLaw) (hinj : BoundaryOrientationLaw) :
    PivotOneCutLaw := by
  classical
  intro n p S hS hroot
  let B := finiteSetBoundary S
  let edge : (↥B) → Edge := fun xy =>
    edgeOfAdjacent xy.val.1 xy.val.2 (Exploration.finiteSetBoundary_mem S xy.val xy.property).2.2
  let img : Finset Edge := Finset.univ.image edge
  let μ := percolationMeasure p
  let F : Edge → ℝ := fun e => μ.real (latticePivotal n e ∩ outerCutEvent n S)
  let G : Vertex × Vertex → ℝ := fun xy =>
    μ.real (RestrictedConnection S (0, 0) xy.1 ∩ outerCutEvent n S)
  have hinjective : Function.Injective edge := by
    intro xy uv he
    apply Subtype.ext
    apply hinj S xy.val uv.val xy.property uv.property
    exact congrArg Subtype.val he
  have himg : img ⊆ boxEdges n := by
    intro e he
    obtain ⟨xy, _, rfl⟩ := Finset.mem_image.mp he
    exact hbox n S hS xy.val xy.property _
  have heq (xy : ↥B) : latticePivotal n (edge xy) ∩ outerCutEvent n S =
      RestrictedConnection S (0, 0) xy.val.1 ∩ outerCutEvent n S := by
    ext ω
    constructor
    · rintro ⟨hp, hc⟩
      obtain ⟨uv, huv, he, hconn⟩ := (hpiv n S hS hroot ω hc (edge xy)).mp hp
      have huvxy : uv = xy.val := by
        apply hinj S uv xy.val huv xy.property
        exact he.symm
      subst uv
      exact ⟨hconn, hc⟩
    · rintro ⟨hconn, hc⟩
      exact ⟨(hpiv n S hS hroot ω hc (edge xy)).mpr
        ⟨xy.val, xy.property, rfl, hconn⟩, hc⟩
  have hzero (e : Edge) (he : e ∈ boxEdges n) (hne : e ∉ img) : F e = 0 := by
    have hempty : latticePivotal n e ∩ outerCutEvent n S = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp hc
      obtain ⟨xy, hxy, heq, _⟩ := (hpiv n S hS hroot ω hc e).mp hp
      apply hne
      apply Finset.mem_image.mpr
      refine ⟨⟨xy, hxy⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      exact heq.symm
    simp [F, hempty]
  change (∑ e ∈ boxEdges n, F e) = ∑ xy ∈ B, G xy
  calc
    _ = ∑ e ∈ img, F e := (Finset.sum_subset himg hzero).symm
    _ = ∑ xy : ↥B, F (edge xy) := by
      dsimp only [img]
      rw [Finset.sum_image]
      intro xy _ uv _ he
      exact hinjective he
    _ = ∑ xy : ↥B, G xy.val := by
      apply Finset.sum_congr rfl
      intro xy _
      simp [F, G, heq xy]
    _ = ∑ xy ∈ B, G xy := Finset.sum_coe_sort B G

/-- Structural finite-sum assembly, with concrete smaller children. -/
theorem pivot_cut_reindex_of_children
    (hone : PivotOneCutLaw) (hpartition : CutInterPartitionLaw)
    (hmeas : ∀ (n : ℕ) (e : Edge), MeasurableSet (latticePivotal n e)) :
    PivotCutSumLaw := by
  classical
  intro n p
  calc
    _ = ∑ e ∈ boxEdges n, ∑ S ∈ admissibleCuts n,
        (percolationMeasure p).real (latticePivotal n e ∩ outerCutEvent n S) := by
      apply Finset.sum_congr rfl
      intro e _
      exact (hpartition n p (latticePivotal n e) (hmeas n e)).symm
    _ = ∑ S ∈ admissibleCuts n, ∑ e ∈ boxEdges n,
        (percolationMeasure p).real (latticePivotal n e ∩ outerCutEvent n S) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S hS
      have hSf := Finset.mem_filter.mp hS
      exact hone n p S (Finset.mem_powerset.mp hSf.1) hSf.2

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.lattice_pivotal_measurable_of_representation
#print axioms Q23.RepairPercolation.FiniteSize.pivot_one_cut_reindex_of_geometry
#print axioms Q23.RepairPercolation.FiniteSize.pivot_cut_reindex_of_children
