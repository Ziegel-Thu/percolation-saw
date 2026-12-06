import Defs

/-! Pure translation invariance of infinite-cluster events in the actual edge
product model. This foundation module must not import Soft or any limit theorem.

The lattice/edge translation and product-measure preservation helpers are
adapted from `src/SoftConcentration.lean`, namespace `Q23.SoftTranslation`
(SHA256 9bf53149883f5b0283cf665f7f7a6aee203d5eaa823e2f77d24a8c1adea4e831).
No Soft module is imported. -/

open MeasureTheory

namespace Q23.RepairTranslation

theorem latticeAdj_translate (x y z : Vertex) :
    latticeAdj (x + z) (y + z) ↔ latticeAdj x y := by
  simp [latticeAdj, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

/-- Translation is an equivalence of the unoriented nearest-neighbour edges. -/
def edge_translation (z : Vertex) : Edge ≃ Edge where
  toFun e := ⟨Sym2.map (fun x : Vertex => x + z) e.val, by
    rcases e with ⟨e, x, y, h, rfl⟩
    exact ⟨x + z, y + z, (latticeAdj_translate x y z).2 h, rfl⟩⟩
  invFun e := ⟨Sym2.map (fun x : Vertex => x - z) e.val, by
    rcases e with ⟨e, x, y, h, rfl⟩
    refine ⟨x - z, y - z, ?_, rfl⟩
    simpa only [sub_eq_add_neg] using
      (latticeAdj_translate x y (-z)).2 h⟩
  left_inv := by
    intro e
    apply Subtype.ext
    change Sym2.map (fun x : Vertex => x - z) (Sym2.map (fun x : Vertex => x + z) e.val) = e.val
    rw [Sym2.map_map]
    have hf : ((fun x : Vertex => x - z) ∘ (fun x : Vertex => x + z)) = id := by
      funext x
      simp
    rw [hf, Sym2.map_id]
    rfl
  right_inv := by
    intro e
    apply Subtype.ext
    change Sym2.map (fun x : Vertex => x + z) (Sym2.map (fun x : Vertex => x - z) e.val) = e.val
    rw [Sym2.map_map]
    have hf : ((fun x : Vertex => x + z) ∘ (fun x : Vertex => x - z)) = id := by
      funext x
      simp
    rw [hf, Sym2.map_id]
    rfl

theorem edge_translation_edgeOfAdjacent (z x y : Vertex) (h : latticeAdj x y) :
    edge_translation z (edgeOfAdjacent x y h) =
      edgeOfAdjacent (x + z) (y + z) ((latticeAdj_translate x y z).2 h) := by
  apply Subtype.ext
  rfl

/-- Pull back every edge coordinate along translation by `z`. -/
def translateEnvironment (z : Vertex) (ω : Environment) : Environment :=
  fun e => ω (edge_translation z e)

/-- The pullback is a measurable equivalence, including on arbitrary events. -/
def translateEnvironmentEquiv (z : Vertex) : Environment ≃ᵐ Environment where
  toFun := translateEnvironment z
  invFun ω := fun e => ω ((edge_translation z).symm e)
  left_inv := by
    intro ω
    funext e
    simp [translateEnvironment]
  right_inv := by
    intro ω
    funext e
    simp [translateEnvironment]
  measurable_toFun := measurable_pi_iff.mpr (fun e => measurable_pi_apply (edge_translation z e))
  measurable_invFun := measurable_pi_iff.mpr (fun e => measurable_pi_apply ((edge_translation z).symm e))

/-- Identically distributed independent edge coordinates are invariant under
    this reindexing. -/
theorem translate_measurePreserving (p : ℝ) (z : Vertex) :
    MeasurePreserving (translateEnvironment z)
      (percolationMeasure p) (percolationMeasure p) := by
  refine ⟨?_, ?_⟩
  · exact measurable_pi_iff.mpr (fun d => measurable_pi_apply (edge_translation z d))
  · exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Edge => edgeMeasure p) (edge_translation z).injective

/-- Open edges correspond exactly, not just in distribution. -/
theorem openAdj_translate (z : Vertex) (ω : Environment) (x y : Vertex) :
    openAdj (translateEnvironment z ω) x y ↔ openAdj ω (x + z) (y + z) := by
  constructor
  · rintro ⟨h, ho⟩
    refine ⟨(latticeAdj_translate x y z).2 h, ?_⟩
    simpa only [translateEnvironment, edge_translation_edgeOfAdjacent] using ho
  · rintro ⟨h, ho⟩
    refine ⟨(latticeAdj_translate x y z).1 h, ?_⟩
    simpa only [translateEnvironment, edge_translation_edgeOfAdjacent] using ho

/-- The complete finite-path reachability relation is transported by translation. -/
theorem reachable_translate (z : Vertex) (ω : Environment) (x y : Vertex) :
    Relation.ReflTransGen (openAdj (translateEnvironment z ω)) x y ↔
      Relation.ReflTransGen (openAdj ω) (x + z) (y + z) := by
  constructor
  · intro h
    exact Relation.ReflTransGen.lift (fun a : Vertex => a + z)
      (fun a b hab => (openAdj_translate z ω a b).1 hab) x y h
  · intro h
    have hstep : ∀ a b, openAdj ω a b →
        openAdj (translateEnvironment z ω) (a - z) (b - z) := by
      intro a b hab
      apply (openAdj_translate z ω (a - z) (b - z)).2
      simpa only [sub_add_cancel] using hab
    have h' := Relation.ReflTransGen.lift (fun a : Vertex => a - z) hstep (x + z) (y + z) h
    change Relation.ReflTransGen (openAdj (translateEnvironment z ω))
      ((x + z) - z) ((y + z) - z) at h'
    simpa only [add_sub_cancel_right] using h'

/-- Translation maps the entire open cluster bijectively onto the translated
    root's cluster in the original configuration. -/
theorem openCluster_translate (z : Vertex) (ω : Environment) (x : Vertex) :
    (fun a : Vertex => a + z) '' openCluster (translateEnvironment z ω) x =
      openCluster ω (x + z) := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (reachable_translate z ω x a).1 ha
  · intro hy
    change Relation.ReflTransGen (openAdj ω) (x + z) y at hy
    refine ⟨y - z, ?_, sub_add_cancel y z⟩
    apply (reachable_translate z ω x (y - z)).2
    simpa only [sub_add_cancel] using hy

/-- The infinite-cluster predicate is preserved configuration by configuration. -/
theorem inInfiniteCluster_translate (z : Vertex) (ω : Environment) (x : Vertex) :
    inInfiniteCluster (translateEnvironment z ω) x ↔ inInfiniteCluster ω (x + z) := by
  unfold inInfiniteCluster
  have hi : Function.Injective (fun a : Vertex => a + z) := fun _ _ h => add_right_cancel h
  rw [← openCluster_translate z ω x, Set.infinite_image_iff hi.injOn]

/-- Pulling the independent edge coordinates back by a lattice translation
transports open-cluster reachability and preserves the measure. -/
theorem infiniteCluster_measure_translation (p : ℝ) (v : Vertex) :
    percolationMeasure p {ω | inInfiniteCluster ω v} =
      percolationMeasure p {ω | inInfiniteCluster ω (0, 0)} := by
  let s : Set Environment := {ω | inInfiniteCluster ω (0, 0)}
  have hpre : translateEnvironment v ⁻¹' s = {ω | inInfiniteCluster ω v} := by
    ext ω
    change inInfiniteCluster (translateEnvironment v ω) (0, 0) ↔ inInfiniteCluster ω v
    have hz : (0, 0) + v = v := by
      change (0 : Vertex) + v = v
      exact zero_add v
    simpa only [hz] using inInfiniteCluster_translate v ω (0, 0)
  calc
    percolationMeasure p {ω | inInfiniteCluster ω v} =
        percolationMeasure p (translateEnvironment v ⁻¹' s) := by rw [hpre]
    _ = ((percolationMeasure p).map (translateEnvironment v)) s := by
      exact ((translateEnvironmentEquiv v).measurableEmbedding.map_apply
        (percolationMeasure p) s).symm
    _ = percolationMeasure p s := by rw [(translate_measurePreserving p v).map_eq]

end Q23.RepairTranslation

#print axioms Q23.RepairTranslation.infiniteCluster_measure_translation
