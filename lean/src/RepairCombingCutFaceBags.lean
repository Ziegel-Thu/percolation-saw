import RepairCombingCutLocalSection

open Set
namespace Q23.Repair

/-- The two concrete checks for a subset of nodes of a finite rooted tree:
closed under least common ancestors, and under ancestor intervals. -/
theorem rootedBagSubtree_of_inf_interval
    {N : Type*} [SemilatticeInf N] [Finite N] (depth : N → ℕ) (hd : StrictMono depth)
    {U : Set N} (hU : U.Nonempty)
    (hInf : ∀ ⦃u v⦄, u ∈ U → v ∈ U → u ⊓ v ∈ U)
    (hInterval : ∀ ⦃u v w⦄, u ∈ U → v ∈ U → u ≤ w → w ≤ v → w ∈ U) :
    RootedBagSubtree U := by
  classical
  letI : Fintype N := Fintype.ofFinite _
  let V := Finset.univ.filter (· ∈ U)
  have hV (x : N) : x ∈ V ↔ x ∈ U := by simp [V]
  obtain ⟨u,hu⟩ := hU
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image V depth ⟨u,(hV u).2 hu⟩
  have hrU := (hV r).1 hr
  refine ⟨r,hrU,?_ ,?_⟩
  · intro x hx
    have hin := hInf hrU hx
    have hle : r ⊓ x ≤ r := inf_le_left
    rcases hle.eq_or_lt with h | h
    · exact h ▸ inf_le_right
    · exact ((not_lt_of_ge (hmin _ ((hV _).2 hin))) (hd h)).elim
  · intro x hx y hry hyx
    exact hInterval hrU hx hry hyx

/-- Primal/dual certificate for the standard three-root-path bag
construction on triangular faces. The running-intersection obligation is
stated before construction, as two exact claims about faces incident to
primal descendants. Neither graph-width nor a bag is a field. -/
structure AnnularTriangularFaceData (G : FiniteMultigraph) (radius : ℕ)
    (F : Type*) [SemilatticeInf F] where
  faceDepth : F → ℕ
  faceDepthStrict : StrictMono faceDepth
  faceAncestors : AncestorsComparable F
  faceCorners : F → Finset G.Vertex
  triangular : ∀ f, (faceCorners f).card ≤ 3
  primalRootPath : G.Vertex → Finset G.Vertex
  rootPathCard : ∀ v, (primalRootPath v).card ≤ radius+1
  ownVertex : ∀ v, v ∈ primalRootPath v
  vertexOnFace : ∀ v, ∃ f, v ∈ faceCorners f
  edgeOnFace : ∀ e, ∃ f, G.src e ∈ faceCorners f ∧ G.dst e ∈ faceCorners f
  primalDescFaces_inf : ∀ v f g,
    (∃ x ∈ faceCorners f, v ∈ primalRootPath x) →
    (∃ y ∈ faceCorners g, v ∈ primalRootPath y) →
    ∃ z ∈ faceCorners (f ⊓ g), v ∈ primalRootPath z
  primalDescFaces_interval : ∀ v f g u,
    (∃ x ∈ faceCorners f, v ∈ primalRootPath x) →
    (∃ y ∈ faceCorners g, v ∈ primalRootPath y) →
    f ≤ u → u ≤ g → ∃ z ∈ faceCorners u, v ∈ primalRootPath z

namespace AnnularTriangularFaceData
variable {G : FiniteMultigraph} {radius : ℕ} {F : Type*} [SemilatticeInf F]

noncomputable def faceBag (D : AnnularTriangularFaceData G radius F) (f : F) : Finset G.Vertex := by
  classical
  exact (D.faceCorners f).biUnion D.primalRootPath

theorem mem_faceBag (D : AnnularTriangularFaceData G radius F) (f : F) (v : G.Vertex) :
    v ∈ D.faceBag f ↔ ∃ x ∈ D.faceCorners f, v ∈ D.primalRootPath x := by
  classical
  exact Finset.mem_biUnion

/-- The bag size is exactly the standard three root paths calculation. -/
theorem faceBag_capacity (D : AnnularTriangularFaceData G radius F) (f : F) :
    (D.faceBag f).card ≤ 3*(radius+1) := by
  classical
  unfold faceBag
  exact (Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => D.rootPathCard x)).trans
    (Nat.mul_le_mul_right _ (D.triangular f))

/-- Checked assembly of the face-cotree bags from the concrete planar
checks. It is independent of any graph-minor theorem and introduces no
axiom. Planar construction of the face data remains a separate premise. -/
noncomputable def toSectionBags [Finite F] (D : AnnularTriangularFaceData G radius F) :
    AnnularSectionBags G (3*(radius+1)) F where
  depth := D.faceDepth
  depth_strict := D.faceDepthStrict
  ancestors := D.faceAncestors
  bags := D.faceBag
  capacity := D.faceBag_capacity
  vertex_support := by
    intro v
    apply rootedBagSubtree_of_inf_interval D.faceDepth D.faceDepthStrict
    · obtain ⟨f,hf⟩ := D.vertexOnFace v
      exact ⟨f,(D.mem_faceBag f v).2 ⟨v,hf,D.ownVertex v⟩⟩
    · intro f g hf hg
      exact (D.mem_faceBag _ _).2 (D.primalDescFaces_inf v f g
        ((D.mem_faceBag _ _).1 hf) ((D.mem_faceBag _ _).1 hg))
    · intro f g u hf hg hfu hug
      exact (D.mem_faceBag _ _).2 (D.primalDescFaces_interval v f g u
        ((D.mem_faceBag _ _).1 hf) ((D.mem_faceBag _ _).1 hg) hfu hug)
  edge_support := by
    intro e
    obtain ⟨f,hs,ht⟩ := D.edgeOnFace e
    exact ⟨f,(D.mem_faceBag _ _).2 ⟨G.src e,hs,D.ownVertex _⟩,
      (D.mem_faceBag _ _).2 ⟨G.dst e,ht,D.ownVertex _⟩⟩

end AnnularTriangularFaceData

#print axioms rootedBagSubtree_of_inf_interval
#print axioms AnnularTriangularFaceData.toSectionBags
end Q23.Repair
