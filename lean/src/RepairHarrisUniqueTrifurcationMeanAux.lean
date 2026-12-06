import RepairHarrisUniqueTrifurcationData
import RepairHarrisUniqueMeasurable

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

attribute [local instance] Classical.propDecidable

private noncomputable def eraseVertexEnvironment (v : Vertex) (ω : Environment) :
    Environment := fun e => if v ∈ e.val then false else ω e

private theorem eraseVertexEnvironment_measurable (v : Vertex) :
    Measurable (eraseVertexEnvironment v) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : v ∈ e.val
  · simpa [eraseVertexEnvironment, he] using
      (measurable_const : Measurable (fun _ : Environment => false))
  · simpa [eraseVertexEnvironment, he] using
      (measurable_pi_apply (X := fun _ : Edge => Bool) e)

private theorem openAdj_eraseVertex_iff (v : Vertex) (ω : Environment) (x y : Vertex) :
    openAdj (eraseVertexEnvironment v ω) x y ↔ deletedAdj ω v x y := by
  constructor
  · rintro ⟨h, ho⟩
    have hn : v ∉ (edgeOfAdjacent x y h).val := by
      intro hm
      simp [eraseVertexEnvironment, hm] at ho
    have hxy : v ≠ x ∧ v ≠ y := by
      simpa only [edgeOfAdjacent, Sym2.mem_iff, not_or] using hn
    refine ⟨⟨h, ?_⟩, Ne.symm hxy.1, Ne.symm hxy.2⟩
    simpa [eraseVertexEnvironment, hn] using ho
  · rintro ⟨⟨h, ho⟩, hx, hy⟩
    refine ⟨h, ?_⟩
    have hn : v ∉ (edgeOfAdjacent x y h).val := by
      change ¬ v ∈ s(x, y)
      rw [Sym2.mem_iff]
      exact not_or.mpr ⟨Ne.symm hx, Ne.symm hy⟩
    simpa [eraseVertexEnvironment, hn] using ho

private theorem deletedCluster_eq_openCluster_eraseVertex (ω : Environment)
    (v x : Vertex) :
    deletedCluster ω v x = openCluster (eraseVertexEnvironment v ω) x := by
  have hrel : deletedAdj ω v = openAdj (eraseVertexEnvironment v ω) := by
    funext a b
    exact propext (openAdj_eraseVertex_iff v ω a b).symm
  simp only [deletedCluster, openCluster, hrel]

private theorem deletedCluster_event_measurable (v x y : Vertex) :
    MeasurableSet {ω : Environment | y ∈ deletedCluster ω v x} := by
  have heq : {ω : Environment | y ∈ deletedCluster ω v x} =
      eraseVertexEnvironment v ⁻¹' {ω : Environment | y ∈ openCluster ω x} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, deletedCluster_eq_openCluster_eraseVertex]
  rw [heq]
  exact (eraseVertexEnvironment_measurable v) (openCluster_event_measurable x y)

private theorem deletedInfinite_event_measurable (v x : Vertex) :
    MeasurableSet {ω : Environment | (deletedCluster ω v x).Infinite} := by
  have heq : {ω : Environment | (deletedCluster ω v x).Infinite} =
      eraseVertexEnvironment v ⁻¹' {ω : Environment | inInfiniteCluster ω x} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, inInfiniteCluster,
      deletedCluster_eq_openCluster_eraseVertex]
  rw [heq]
  exact (eraseVertexEnvironment_measurable v) (infiniteRoot_event_measurable x)

/-- The encounter event uses three genuine infinite components after deleting
one vertex. Its measurability follows from countable finite-path events. -/
theorem trifurcation_event_measurable (v : Vertex) :
    MeasurableSet {ω : Environment | Trifurcation ω v} := by
  simp only [Trifurcation, Set.setOf_exists, Set.setOf_and, Set.setOf_forall]
  refine MeasurableSet.iUnion fun a =>
    (MeasurableSet.iInter fun i =>
      (openCluster_event_measurable v (a i)).inter
        (deletedInfinite_event_measurable v (a i))).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _hij => ?_
  simpa only [Set.compl_setOf] using
    (deletedCluster_event_measurable v (a i) (a j)).compl

private theorem deletedAdj_translate (z : Vertex) (ω : Environment) (v x y : Vertex) :
    deletedAdj (RepairTranslation.translateEnvironment z ω) v x y ↔
      deletedAdj ω (v + z) (x + z) (y + z) := by
  simp [deletedAdj, RepairTranslation.openAdj_translate]

private theorem deletedReachable_translate (z : Vertex) (ω : Environment)
    (v x y : Vertex) :
    y ∈ deletedCluster (RepairTranslation.translateEnvironment z ω) v x ↔
      y + z ∈ deletedCluster ω (v + z) (x + z) := by
  constructor
  · intro h
    exact Relation.ReflTransGen.lift (fun a : Vertex => a + z)
      (fun a b hab => (deletedAdj_translate z ω v a b).1 hab) x y h
  · intro h
    have hstep : ∀ a b, deletedAdj ω (v + z) a b →
        deletedAdj (RepairTranslation.translateEnvironment z ω) v (a - z) (b - z) := by
      intro a b hab
      apply (deletedAdj_translate z ω v (a - z) (b - z)).2
      simpa only [sub_add_cancel] using hab
    have h' := Relation.ReflTransGen.lift (fun a : Vertex => a - z)
      hstep (x + z) (y + z) h
    change Relation.ReflTransGen (deletedAdj (RepairTranslation.translateEnvironment z ω) v)
      ((x + z) - z) ((y + z) - z) at h'
    change Relation.ReflTransGen (deletedAdj (RepairTranslation.translateEnvironment z ω) v) x y
    simpa only [add_sub_cancel_right] using h'

private theorem deletedCluster_translate (z : Vertex) (ω : Environment) (v x : Vertex) :
    (fun a : Vertex => a + z) ''
        deletedCluster (RepairTranslation.translateEnvironment z ω) v x =
      deletedCluster ω (v + z) (x + z) := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (deletedReachable_translate z ω v x a).1 ha
  · intro hy
    refine ⟨y - z, ?_, sub_add_cancel y z⟩
    apply (deletedReachable_translate z ω v x (y - z)).2
    simpa only [sub_add_cancel] using hy

private theorem deletedInfinite_translate (z : Vertex) (ω : Environment) (v x : Vertex) :
    (deletedCluster (RepairTranslation.translateEnvironment z ω) v x).Infinite ↔
      (deletedCluster ω (v + z) (x + z)).Infinite := by
  have hi : Function.Injective (fun a : Vertex => a + z) :=
    fun _ _ h => add_right_cancel h
  rw [← deletedCluster_translate z ω v x, Set.infinite_image_iff hi.injOn]

/-- All three branches and their separation are transported by the actual
lattice translation, configuration by configuration. -/
theorem trifurcation_translate (z : Vertex) (ω : Environment) (v : Vertex) :
    Trifurcation (RepairTranslation.translateEnvironment z ω) v ↔
      Trifurcation ω (v + z) := by
  constructor
  · rintro ⟨a, ha, hdis⟩
    refine ⟨(fun i => a i + z), ?_, ?_⟩
    · intro i
      exact ⟨(RepairTranslation.reachable_translate z ω v (a i)).1 (ha i).1,
        (deletedInfinite_translate z ω v (a i)).1 (ha i).2⟩
    · intro i j hij hconn
      exact hdis i j hij ((deletedReachable_translate z ω v (a i) (a j)).2 hconn)
  · rintro ⟨a, ha, hdis⟩
    refine ⟨(fun i => a i - z), ?_, ?_⟩
    · intro i
      constructor
      · apply (RepairTranslation.reachable_translate z ω v (a i - z)).2
        simpa only [sub_add_cancel, openCluster, Set.mem_setOf_eq] using (ha i).1
      · apply (deletedInfinite_translate z ω v (a i - z)).2
        simpa only [sub_add_cancel] using (ha i).2
    · intro i j hij hconn
      apply hdis i j hij
      have h := (deletedReachable_translate z ω v (a i - z) (a j - z)).1 hconn
      simpa only [sub_add_cancel] using h

/-- The genuine product-law symmetry converts deterministic covariance into
equality of encounter probabilities at every root. -/
theorem trifurcation_measure_translation (p : ℝ) (v : Vertex) :
    percolationMeasure p {ω | Trifurcation ω v} =
      percolationMeasure p {ω | Trifurcation ω (0, 0)} := by
  let s : Set Environment := {ω | Trifurcation ω (0, 0)}
  have hpre : RepairTranslation.translateEnvironment v ⁻¹' s =
      {ω | Trifurcation ω v} := by
    ext ω
    change Trifurcation (RepairTranslation.translateEnvironment v ω) (0, 0) ↔
      Trifurcation ω v
    have hz : (0, 0) + v = v := by
      change (0 : Vertex) + v = v
      exact zero_add v
    simpa only [hz] using trifurcation_translate v ω (0, 0)
  calc
    percolationMeasure p {ω | Trifurcation ω v} =
        percolationMeasure p (RepairTranslation.translateEnvironment v ⁻¹' s) := by rw [hpre]
    _ = ((percolationMeasure p).map (RepairTranslation.translateEnvironment v)) s :=
      ((RepairTranslation.translateEnvironmentEquiv v).measurableEmbedding.map_apply
        (percolationMeasure p) s).symm
    _ = percolationMeasure p s := by
      rw [(RepairTranslation.translate_measurePreserving p v).map_eq]

/-- Integrable encounter indicators have the origin encounter probability as
their mean. No boundary/forest estimate is used here. -/
theorem trifurcation_indicator_data (p : ℝ) (v : Vertex) :
    Integrable (fun ω : Environment => if Trifurcation ω v then (1 : ℝ) else 0)
      (percolationMeasure p) ∧
    (∫ ω : Environment, if Trifurcation ω v then (1 : ℝ) else 0 ∂percolationMeasure p) =
      (percolationMeasure p {ω | Trifurcation ω (0, 0)}).toReal := by
  classical
  have heq : (fun ω : Environment => if Trifurcation ω v then (1 : ℝ) else 0) =
      {ω : Environment | Trifurcation ω v}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  rw [heq]
  refine ⟨(integrable_const (1 : ℝ)).indicator (trifurcation_event_measurable v), ?_⟩
  rw [integral_indicator_const _ (trifurcation_event_measurable v)]
  simp only [smul_eq_mul, mul_one]
  exact congrArg ENNReal.toReal (trifurcation_measure_translation p v)

/-- The elementary box-cardinality calculation already used privately in
RepairDuality, exposed here with the real cast needed by the finite sum. -/
theorem trifurcation_originBox_card (n : ℕ) :
    ((originBoxVertices n).card : ℝ) = (2 * (n : ℝ) + 1) ^ 2 := by
  have hi : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by
    have he : (n : ℤ) + 1 - -(n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, Int.toNat_natCast]
  have hc : (originBoxVertices n).card = (2 * n + 1) ^ 2 := by
    simp only [originBoxVertices, Finset.product_eq_sprod, Finset.card_product,
      Int.card_Icc, hi, pow_two]
  exact_mod_cast hc

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.trifurcation_event_measurable
#print axioms Q23.RepairPercolation.Harris.trifurcation_translate
#print axioms Q23.RepairPercolation.Harris.trifurcation_indicator_data
#print axioms Q23.RepairPercolation.Harris.trifurcation_originBox_card
