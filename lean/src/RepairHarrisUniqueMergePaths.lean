import RepairHarrisUniqueData

namespace Q23.RepairPercolation.Harris

/-- Inclusion of the opened finite edge sets preserves all finite paths. -/
theorem opening_cluster_finset_mono (ω : Environment) {I J : Finset Edge}
    (hIJ : I ⊆ J) (v : Vertex) :
    openCluster (forceFinite I (fun _ => true) ω) v ⊆
      openCluster (forceFinite J (fun _ => true) ω) v := by
  apply Relation.ReflTransGen.mono
  rintro x y ⟨hadj, hopen⟩
  refine ⟨hadj, ?_⟩
  by_cases he : edgeOfAdjacent x y hadj ∈ J
  · simp [forceFinite, he]
  · have hi : edgeOfAdjacent x y hadj ∉ I := fun h => he (hIJ h)
    simpa [forceFinite, he, hi] using hopen

/-- Explicit horizontal and vertical integer paths connect the full lattice. -/
theorem lattice_reachable (v w : Vertex) : Relation.ReflTransGen latticeAdj v w := by
  have horizontal (a b y : ℤ) :
      Relation.ReflTransGen latticeAdj (a, y) (b, y) := by
    refine Int.inductionOn' b a Relation.ReflTransGen.refl ?_ ?_
    · intro k _ ih
      exact ih.tail (by simp [latticeAdj])
    · intro k _ ih
      exact ih.tail (by simp [latticeAdj])
  have vertical (x a b : ℤ) :
      Relation.ReflTransGen latticeAdj (x, a) (x, b) := by
    refine Int.inductionOn' b a Relation.ReflTransGen.refl ?_ ?_
    · intro k _ ih
      exact ih.tail (by simp [latticeAdj])
    · intro k _ ih
      exact ih.tail (by simp [latticeAdj])
  exact (horizontal v.1 w.1 v.2).trans (vertical w.1 v.2 w.2)

/-- A finite lattice path is realized by opening its actual finite edge set. -/
theorem finite_opening_of_lattice_path (ω : Environment) (v w : Vertex)
    (hpath : Relation.ReflTransGen latticeAdj v w) :
    ∃ I : Finset Edge, w ∈ openCluster (forceFinite I (fun _ => true) ω) v := by
  classical
  induction hpath with
  | refl => exact ⟨∅, Relation.ReflTransGen.refl⟩
  | @tail y z _ hstep ih =>
    obtain ⟨I, hI⟩ := ih
    let e := edgeOfAdjacent y z hstep
    refine ⟨insert e I, ?_⟩
    have hy := opening_cluster_finset_mono ω (Finset.subset_insert e I) v hI
    apply hy.tail
    exact ⟨hstep, by simp [forceFinite, e]⟩

theorem finite_opening_connects_pair (ω : Environment) (v w : Vertex) :
    ∃ I : Finset Edge, w ∈ openCluster (forceFinite I (fun _ => true) ω) v :=
  finite_opening_of_lattice_path ω v w (lattice_reachable v w)

/-- Taking the finite union of pairwise path supports connects all the roots. -/
theorem opening_connects_finite_roots_aux (ω : Environment) (V : Finset Vertex) :
    ∃ I : Finset Edge, ∀ v ∈ V, ∀ w ∈ V,
      w ∈ openCluster (forceFinite I (fun _ => true) ω) v := by
  classical
  let support : Vertex × Vertex → Finset Edge := fun vw =>
    Classical.choose (finite_opening_connects_pair ω vw.1 vw.2)
  let I : Finset Edge := (V.product V).biUnion support
  refine ⟨I, ?_⟩
  intro v hv w hw
  have hsub : support (v, w) ⊆ I := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, he⟩
  exact opening_cluster_finset_mono ω hsub v
    (Classical.choose_spec (finite_opening_connects_pair ω v w))

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.opening_connects_finite_roots_aux
