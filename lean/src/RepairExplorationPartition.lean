import RepairExplorationData

open MeasureTheory
open scoped BigOperators

namespace Q23.RepairPercolation.Exploration

/-- Finite disjoint fibers of the ACTUAL restricted cluster, including the
impossible root-not-in-C fibers of mass zero. -/
theorem cluster_partition_mass_of_support
    (hcluster : ClusterSupport) : ClusterPartitionLaw := by
  classical
  intro q S hroot x
  let T := S.powerset.filter (fun C => x ∈ C)
  have hle (I : Set Edge) : coordinateSigma I ≤ (inferInstance : MeasurableSpace Environment) := by
    apply iSup_le
    intro e
    apply iSup_le
    intro he
    exact (measurable_pi_apply (X := fun _ : Edge => Bool) e).comap_le
  have hmeas : ∀ C ∈ T, MeasurableSet (clusterEvent S C) := by
    intro C hC
    apply hle (revealEdges S C) _
    apply hcluster S C hroot
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
  have hd : Set.PairwiseDisjoint (T : Set (Finset Vertex)) (clusterEvent S) := by
    intro C hC D hD hne
    apply Set.disjoint_left.mpr
    intro ω hωC hωD
    apply hne
    exact hωC.symm.trans hωD
  have hunion : (⋃ C ∈ T, clusterEvent S C) = RestrictedConnection S (0, 0) x := by
    ext ω
    simp only [Set.mem_iUnion, clusterEvent, Set.mem_setOf_eq]
    constructor
    · rintro ⟨C, hC, hEq⟩
      have hx : x ∈ restrictedCluster ω S := by
        rw [hEq]
        exact (Finset.mem_filter.mp hC).2
      exact (Finset.mem_filter.mp hx).2
    · intro hω
      have hxS : x ∈ S := hω.2.1
      have hx : x ∈ restrictedCluster ω S := Finset.mem_filter.mpr ⟨hxS, hω⟩
      have hsub : restrictedCluster ω S ⊆ S := Finset.filter_subset _ _
      refine ⟨restrictedCluster ω S, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hx⟩
  rw [← hunion, measure_biUnion_finset hd hmeas]

/-- Translate an actual self-avoiding walk, preserving its length and root. -/
def explorationTranslateSAW (z : Vertex) {v : Vertex} {n : ℕ} (γ : SAW v n) : SAW (v + z) n where
  vertices := fun i => γ.vertices i + z
  start := by simpa only [γ.start]
  adjacent := by
    intro i
    exact (RepairTranslation.latticeAdj_translate _ _ z).2 (γ.adjacent i)
  injective := by
    intro i j h
    exact γ.injective (add_right_cancel h)

private theorem exploration_saw_ext {v : Vertex} {n : ℕ} (γ δ : SAW v n)
    (h : γ.vertices = δ.vertices) : γ = δ := by
  cases γ with
  | mk γv γs γa γi =>
    cases δ with
    | mk δv δs δa δi =>
      dsimp at h
      cases h
      rfl

/-- Translation is bijective on actual rooted walks. -/
def explorationSAWEquiv (z v : Vertex) (n : ℕ) : SAW v n ≃ SAW (v + z) n where
  toFun := explorationTranslateSAW z
  invFun γ :=
    { vertices := fun i => γ.vertices i - z
      start := by simpa only [γ.start, add_sub_cancel_right]
      adjacent := by
        intro i
        apply (RepairTranslation.latticeAdj_translate (γ.vertices i.castSucc - z)
          (γ.vertices i.succ - z) z).1
        simpa only [sub_add_cancel] using γ.adjacent i
      injective := by
        intro i j h
        apply γ.injective
        have h' := congrArg (fun x : Vertex => x + z) h
        simpa only [sub_add_cancel] using h' }
  left_inv := by
    intro γ
    apply exploration_saw_ext
    funext i
    exact add_sub_cancel_right _ _
  right_inv := by
    intro γ
    apply exploration_saw_ext
    funext i
    exact sub_add_cancel _ _

/-- Every traversed edge translates, with the same Bool state in the pulled-back environment. -/
theorem exploration_translate_open (z : Vertex) (ω : Environment) {v : Vertex} {n : ℕ}
    (γ : SAW v n) :
    isOpenWalk (RepairTranslation.translateEnvironment z ω) γ ↔
      isOpenWalk ω (explorationTranslateSAW z γ) := by
  classical
  have hedges : walkEdges (explorationTranslateSAW z γ) =
      (walkEdges γ).image (RepairTranslation.edge_translation z) := by
    simp only [walkEdges, Finset.image_image]
    apply Finset.image_congr
    intro i hi
    exact (RepairTranslation.edge_translation_edgeOfAdjacent z (γ.vertices i.castSucc)
      (γ.vertices i.succ) (γ.adjacent i)).symm
  unfold isOpenWalk
  rw [hedges]
  constructor
  · intro h e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact h d hd
  · intro h d hd
    exact h _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩)

/-- Translation preserves membership of the actual closed lattice box. -/
theorem exploration_box_translate (x y z : Vertex) (r : ℝ) :
    y + z ∈ box (x + z) r ↔ y ∈ box x r := by
  simp [box, Prod.fst_add, Prod.snd_add, Int.cast_add, add_sub_add_right_eq_sub]

/-- Open connection outside a box translates configuration by configuration. -/
theorem exploration_openConnection_translate (z v : Vertex) (ω : Environment) (r : ℕ) :
    RepairTranslation.translateEnvironment z ω ∈ OpenConnection v r ↔
      ω ∈ OpenConnection (v + z) r := by
  constructor
  · rintro ⟨n, γ, hopen, hout⟩
    refine ⟨n, explorationTranslateSAW z γ, (exploration_translate_open z ω γ).1 hopen, ?_⟩
    exact fun h => hout ((exploration_box_translate v _ z r).1 h)
  · rintro ⟨n, γ, hopen, hout⟩
    let δ : SAW v n := (explorationSAWEquiv z v n).symm γ
    have heq : explorationTranslateSAW z δ = γ := (explorationSAWEquiv z v n).apply_symm_apply γ
    have hδopen : isOpenWalk (RepairTranslation.translateEnvironment z ω) δ := by
      apply (exploration_translate_open z ω δ).2
      simpa only [heq] using hopen
    refine ⟨n, δ, hδopen, ?_⟩
    intro hin
    apply hout
    have hbox := (exploration_box_translate v (δ.vertices (Fin.last n)) z r).2 hin
    have hv := congrArg (fun η : SAW (v + z) n => η.vertices (Fin.last n)) heq
    change δ.vertices (Fin.last n) + z = γ.vertices (Fin.last n) at hv
    rwa [hv] at hbox

/-- Reuse the real RepairTranslation product-law preservation and actual SAW
translation. -/
theorem openConnection_measure_translation : OpenStationarity := by
  intro q x r
  let E := OpenConnection (0, 0) r
  have hpre : RepairTranslation.translateEnvironment x ⁻¹' E = OpenConnection x r := by
    ext ω
    change RepairTranslation.translateEnvironment x ω ∈ OpenConnection (0, 0) r ↔
      ω ∈ OpenConnection x r
    have hz : (0, 0) + x = x := zero_add x
    simpa only [hz] using exploration_openConnection_translate x (0, 0) ω r
  calc
    percolationMeasure q (OpenConnection x r) =
        percolationMeasure q (RepairTranslation.translateEnvironment x ⁻¹' E) := by rw [hpre]
    _ = ((percolationMeasure q).map (RepairTranslation.translateEnvironment x)) E := by
      exact ((RepairTranslation.translateEnvironmentEquiv x).measurableEmbedding.map_apply
        (percolationMeasure q) E).symm
    _ = percolationMeasure q E := by rw [(RepairTranslation.translate_measurePreserving q x).map_eq]

end Q23.RepairPercolation.Exploration
#print axioms Q23.RepairPercolation.Exploration.cluster_partition_mass_of_support
#print axioms Q23.RepairPercolation.Exploration.openConnection_measure_translation
