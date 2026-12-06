import RepairExplorationData

open MeasureTheory
namespace Q23.RepairPercolation.Exploration

/-- Every revealed coordinate is measurable in the declared coordinate σ-field. -/
theorem coordinate_measurable (I : Set Edge) (e : Edge) (he : e ∈ I) :
    Measurable[coordinateSigma I, inferInstance] (fun ω : Environment => ω e) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le e (le_iSup_of_le he le_rfl)

/-- Open-walk cylinder supported on the actual set of its edges. -/
theorem open_walk_supported {v : Vertex} {n : ℕ} (γ : SAW v n) (I : Set Edge)
    (hI : ∀ e ∈ walkEdges γ, e ∈ I) :
    EventSupported I {ω | isOpenWalk ω γ} := by
  classical
  change MeasurableSet[coordinateSigma I] {ω | ∀ e ∈ walkEdges γ, ω e = true}
  have heq : {ω : Environment | ∀ e ∈ walkEdges γ, ω e = true} =
      ⋂ e ∈ walkEdges γ, {ω : Environment | ω e = true} := by
    ext ω
    simp
  rw [heq]
  apply Finset.measurableSet_biInter
  intro e he
  exact (coordinate_measurable I e (hI e he)) (measurableSet_singleton true)

/-- A walk whose vertices avoid C uses only edges supported outside C. -/
theorem avoid_walk_edges {v : Vertex} {n : ℕ} (γ : SAW v n) (C : Finset Vertex)
    (hγ : ∀ i : Fin (n + 1), γ.vertices i ∉ C) :
    ∀ e ∈ walkEdges γ, e ∈ outsideEdges C := by
  classical
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  change ∀ x ∈ s(γ.vertices i.castSucc, γ.vertices i.succ), x ∉ C
  exact Sym2.forall_mem_pair.mpr ⟨hγ i.castSucc, hγ i.succ⟩

/-- Fixed-S internal edges form a finite set. -/
theorem inner_edges_finset_finite (S : Finset Vertex) :
    (innerEdges (S : Set Vertex)).Finite := by
  have hv : (S : Set Vertex).Finite := S.finite_toSet
  have hp := hv.prod hv
  have himage := hp.image (fun p : Vertex × Vertex => s(p.1, p.2))
  have hsub : (Subtype.val : Edge → Sym2 Vertex) '' (innerEdges (S : Set Vertex)) ⊆
      (fun p : Vertex × Vertex => s(p.1, p.2)) '' ((S : Set Vertex).prod (S : Set Vertex)) := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨x, y, _, hxy⟩ := e.property
    have hx : x ∈ e.val := by rw [hxy]; simp
    have hy : y ∈ e.val := by rw [hxy]; simp
    exact ⟨(x, y), ⟨he x hx, he y hy⟩, hxy.symm⟩
  exact Set.Finite.of_finite_image (himage.subset hsub) Subtype.val_injective.injOn

/-- Agreement on revealed edges preserves open adjacency out of C inside S. -/
theorem revealed_openAdj_iff (S C : Finset Vertex) (ω ω' : Environment)
    (hagree : ∀ e ∈ revealEdges S C, ω e = ω' e)
    (x y : Vertex) (hx : x ∈ S) (hy : y ∈ S) (hC : x ∈ C) :
    openAdj ω x y ↔ openAdj ω' x y := by
  constructor <;> rintro ⟨hxy, hopen⟩
  · refine ⟨hxy, ?_⟩
    have he : edgeOfAdjacent x y hxy ∈ revealEdges S C := by
      constructor
      · change ∀ z ∈ s(x, y), z ∈ S
        exact Sym2.forall_mem_pair.mpr ⟨hx, hy⟩
      · exact ⟨x, hC, Sym2.mem_mk_left x y⟩
    rw [← hagree _ he]
    exact hopen
  · refine ⟨hxy, ?_⟩
    have he : edgeOfAdjacent x y hxy ∈ revealEdges S C := by
      constructor
      · change ∀ z ∈ s(x, y), z ∈ S
        exact Sym2.forall_mem_pair.mpr ⟨hx, hy⟩
      · exact ⟨x, hC, Sym2.mem_mk_left x y⟩
    rw [hagree _ he]
    exact hopen

/-- A fixed restricted cluster is unchanged by modifying unrevealed edges. -/
theorem cluster_event_invariant (S C : Finset Vertex) (hroot : (0, 0) ∈ S)
    (ω ω' : Environment) (hcluster : restrictedCluster ω S = C)
    (hagree : ∀ e ∈ revealEdges S C, ω e = ω' e) :
    restrictedCluster ω' S = C := by
  classical
  let R (η : Environment) (a b : Vertex) := a ∈ S ∧ b ∈ S ∧ openAdj η a b
  have hmem (η : Environment) (y : Vertex) : y ∈ restrictedCluster η S ↔
      y ∈ S ∧ Relation.ReflTransGen (R η) (0, 0) y := by
    simp [restrictedCluster, RestrictedConnection, hroot, R]
  have hinC (y : Vertex) (hy : y ∈ S) (hp : Relation.ReflTransGen (R ω) (0, 0) y) :
      y ∈ C := by
    rw [← hcluster]
    exact (hmem ω y).2 ⟨hy, hp⟩
  have hforward (y : Vertex) (hp : Relation.ReflTransGen (R ω) (0, 0) y) :
      Relation.ReflTransGen (R ω') (0, 0) y := by
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail z w hp hstep ih =>
      obtain ⟨hzS, hwS, hopen⟩ := hstep
      have hzC := hinC z hzS hp
      exact ih.tail ⟨hzS, hwS, (revealed_openAdj_iff S C ω ω' hagree z w hzS hwS hzC).1 hopen⟩
  have hback (y : Vertex) (hp : Relation.ReflTransGen (R ω') (0, 0) y) :
      Relation.ReflTransGen (R ω) (0, 0) y := by
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail z w hp hstep ih =>
      obtain ⟨hzS, hwS, hopen⟩ := hstep
      have hzC := hinC z hzS ih
      exact ih.tail ⟨hzS, hwS, (revealed_openAdj_iff S C ω ω' hagree z w hzS hwS hzC).2 hopen⟩
  apply Finset.ext
  intro y
  rw [← hcluster, hmem ω' y, hmem ω y]
  exact and_congr_right (fun _ => ⟨hback y, hforward y⟩)

/-- A finite-coordinate-invariant event is measurable in that coordinate σ-field. -/
theorem finite_coordinates_support (I : Set Edge) (hI : I.Finite) (E : Set Environment)
    (hInv : ∀ ω ω' : Environment, (∀ e ∈ I, ω e = ω' e) → ω ∈ E → ω' ∈ E) :
    EventSupported I E := by
  classical
  let F := hI.toFinset
  let J := {e : Edge // e ∈ F}
  let restrict : Environment → (J → Bool) := fun ω e => ω e.val
  let extend : (J → Bool) → Environment := fun a e =>
    if he : e ∈ F then a ⟨e, he⟩ else false
  have hF (e : Edge) : e ∈ F ↔ e ∈ I := by simp [F]
  have hcoord (ω : Environment) (e : Edge) (he : e ∈ I) :
      extend (restrict ω) e = ω e := by
    simp [extend, restrict, (hF e).2 he]
  letI : MeasurableSpace Environment := coordinateSigma I
  have hrestrict : Measurable restrict := by
    apply measurable_pi_lambda
    intro e
    exact coordinate_measurable I e.val ((hF e.val).1 e.property)
  let B : Set (J → Bool) := {a | extend a ∈ E}
  have hB : MeasurableSet B := (Set.toFinite B).measurableSet
  have heq : E = restrict ⁻¹' B := by
    ext ω
    change ω ∈ E ↔ extend (restrict ω) ∈ E
    constructor
    · exact hInv ω (extend (restrict ω)) (fun e he => (hcoord ω e he).symm)
    · exact hInv (extend (restrict ω)) ω (fun e he => hcoord ω e he)
  rw [heq]
  exact hrestrict hB

/-- For fixed C, the cluster event only reveals internal edges touching C. -/
theorem cluster_event_supported : ClusterSupport := by
  classical
  intro S C hroot hCS
  apply finite_coordinates_support
  · exact (inner_edges_finset_finite S).subset (fun _ he => he.1)
  · intro ω ω' hagree hω
    change restrictedCluster ω' S = C
    exact cluster_event_invariant S C hroot ω ω' hω hagree

/-- Countable union of actual finite-SAW cylinders, all edges outside C. -/
theorem avoid_connection_supported : TailSupport := by
  classical
  intro C y r
  let P (n : ℕ) (γ : SAW y n) : Prop :=
    (∀ i : Fin (n + 1), γ.vertices i ∉ C) ∧ γ.vertices (Fin.last n) ∉ box y (r : ℝ)
  have heq : AvoidConnection C y r =
      ⋃ n : ℕ, ⋃ γ : {γ : SAW y n // P n γ}, {ω | isOpenWalk ω γ.1} := by
    ext ω
    simp only [AvoidConnection, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨n, γ, ho, hav, hout⟩
      exact ⟨n, ⟨γ, hav, hout⟩, ho⟩
    · rintro ⟨n, ⟨γ, hav, hout⟩, ho⟩
      exact ⟨n, γ, ho, hav, hout⟩
  unfold EventSupported
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro γ
  exact open_walk_supported γ.1 _ (avoid_walk_edges γ.1 C γ.2.1)

end Q23.RepairPercolation.Exploration
#print axioms Q23.RepairPercolation.Exploration.cluster_event_supported
#print axioms Q23.RepairPercolation.Exploration.avoid_connection_supported
