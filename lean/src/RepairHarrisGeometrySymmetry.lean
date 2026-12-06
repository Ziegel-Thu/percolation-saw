import RepairHarrisGeometryData

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris
namespace Symmetry

/-- Any genuine lattice automorphism acts on the physical unoriented edges. -/
def edgeEquiv (e : Vertex ≃ Vertex)
    (h : ∀ x y, latticeAdj (e x) (e y) ↔ latticeAdj x y) : Edge ≃ Edge where
  toFun a := ⟨Sym2.map e a.val, by
    rcases a with ⟨a, x, y, hxy, rfl⟩
    exact ⟨e x, e y, (h x y).2 hxy, rfl⟩⟩
  invFun a := ⟨Sym2.map e.symm a.val, by
    rcases a with ⟨a, x, y, hxy, rfl⟩
    refine ⟨e.symm x, e.symm y, ?_, rfl⟩
    exact (h _ _).1 (by simpa only [e.apply_symm_apply] using hxy)⟩
  left_inv a := by
    apply Subtype.ext
    change Sym2.map e.symm (Sym2.map e a.val) = a.val
    rw [Sym2.map_map]
    have hh : e.symm ∘ e = id := by funext x; exact e.symm_apply_apply x
    rw [hh, Sym2.map_id]
    rfl
  right_inv a := by
    apply Subtype.ext
    change Sym2.map e (Sym2.map e.symm a.val) = a.val
    rw [Sym2.map_map]
    have hh : e ∘ e.symm = id := by funext x; exact e.apply_symm_apply x
    rw [hh, Sym2.map_id]
    rfl

def pullback (e : Edge ≃ Edge) (ω : Environment) : Environment := fun a => ω (e a)

def pullbackEquiv (e : Edge ≃ Edge) : Environment ≃ᵐ Environment where
  toFun := pullback e
  invFun := pullback e.symm
  left_inv ω := by funext a; simp [pullback]
  right_inv ω := by funext a; simp [pullback]
  measurable_toFun := measurable_pi_iff.mpr (fun a => measurable_pi_apply (e a))
  measurable_invFun := measurable_pi_iff.mpr (fun a => measurable_pi_apply (e.symm a))

theorem pullback_preserving (p : ℝ) (e : Edge ≃ Edge) :
    MeasurePreserving (pullback e) (percolationMeasure p) (percolationMeasure p) :=
  ⟨(pullbackEquiv e).measurable,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Edge => edgeMeasure p) e.injective⟩

theorem pullback_measure (p : ℝ) (e : Edge ≃ Edge) (A : Set Environment) :
    percolationMeasure p (pullback e ⁻¹' A) = percolationMeasure p A := by
  calc
    _ = ((percolationMeasure p).map (pullback e)) A :=
      ((pullbackEquiv e).measurableEmbedding.map_apply _ _).symm
    _ = _ := by rw [(pullback_preserving p e).map_eq]

theorem openAdj_pullback (e : Vertex ≃ Vertex)
    (h : ∀ x y, latticeAdj (e x) (e y) ↔ latticeAdj x y)
    (ω : Environment) (x y : Vertex) :
    openAdj (pullback (edgeEquiv e h) ω) x y ↔ openAdj ω (e x) (e y) := by
  constructor
  · rintro ⟨hxy, hh⟩
    exact ⟨(h x y).2 hxy, hh⟩
  · rintro ⟨hxy, hh⟩
    exact ⟨(h x y).1 hxy, hh⟩

theorem exteriorAdj_pullback (e : Vertex ≃ Vertex)
    (h : ∀ x y, latticeAdj (e x) (e y) ↔ latticeAdj x y)
    (lo hi : ℤ) (hsq : ∀ x, e x ∈ square lo hi ↔ x ∈ square lo hi)
    (ω : Environment) (x y : Vertex) :
    squareExteriorAdj lo hi (pullback (edgeEquiv e h) ω) x y ↔
      squareExteriorAdj lo hi ω (e x) (e y) := by
  simp only [squareExteriorAdj, openAdj_pullback, hsq]

theorem exteriorCluster_image (e : Vertex ≃ Vertex)
    (h : ∀ x y, latticeAdj (e x) (e y) ↔ latticeAdj x y)
    (lo hi : ℤ) (hsq : ∀ x, e x ∈ square lo hi ↔ x ∈ square lo hi)
    (ω : Environment) (x : Vertex) :
    e '' squareExteriorCluster lo hi (pullback (edgeEquiv e h) ω) x =
      squareExteriorCluster lo hi ω (e x) := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact Relation.ReflTransGen.lift e
      (fun a b hab => (exteriorAdj_pullback e h lo hi hsq ω a b).1 hab) x v hv
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hstep : ∀ a b, squareExteriorAdj lo hi ω a b →
        squareExteriorAdj lo hi (pullback (edgeEquiv e h) ω) (e.symm a) (e.symm b) := by
      intro a b hab
      apply (exteriorAdj_pullback e h lo hi hsq ω _ _).2
      simpa only [e.apply_symm_apply] using hab
    have hv := Relation.ReflTransGen.lift e.symm hstep (e x) y hy
    change Relation.ReflTransGen (squareExteriorAdj lo hi (pullback (edgeEquiv e h) ω))
      (e.symm (e x)) (e.symm y) at hv
    change Relation.ReflTransGen (squareExteriorAdj lo hi (pullback (edgeEquiv e h) ω))
      x (e.symm y)
    simpa only [e.symm_apply_apply] using hv

theorem squareArm_pullback (e : Vertex ≃ Vertex)
    (h : ∀ x y, latticeAdj (e x) (e y) ↔ latticeAdj x y)
    (lo hi : ℤ) (hsq : ∀ x, e x ∈ square lo hi ↔ x ∈ square lo hi)
    (s t : Fin 4) (hside : ∀ x, e x ∈ squareSide lo hi t ↔ x ∈ squareSide lo hi s) :
    pullback (edgeEquiv e h) ⁻¹' SquareArm lo hi s = SquareArm lo hi t := by
  ext ω
  change (∃ v ∈ squareSide lo hi s,
      (squareExteriorCluster lo hi (pullback (edgeEquiv e h) ω) v).Infinite) ↔
    ∃ v ∈ squareSide lo hi t, (squareExteriorCluster lo hi ω v).Infinite
  have hinf (x : Vertex) :
      (squareExteriorCluster lo hi (pullback (edgeEquiv e h) ω) x).Infinite ↔
        (squareExteriorCluster lo hi ω (e x)).Infinite := by
    rw [← exteriorCluster_image e h lo hi hsq ω x, Set.infinite_image_iff e.injective.injOn]
  constructor
  · rintro ⟨v, hv, hh⟩
    exact ⟨e v, (hside v).2 hv, (hinf v).1 hh⟩
  · rintro ⟨v, hv, hh⟩
    refine ⟨e.symm v, (hside _).1 (by simpa only [e.apply_symm_apply] using hv), ?_⟩
    exact (hinf _).2 (by simpa only [e.apply_symm_apply] using hh)

theorem side_complement_measure_eq (p : ℝ) (e : Vertex ≃ Vertex)
    (h : ∀ x y, latticeAdj (e x) (e y) ↔ latticeAdj x y)
    (lo hi : ℤ) (hsq : ∀ x, e x ∈ square lo hi ↔ x ∈ square lo hi)
    (s t : Fin 4) (hside : ∀ x, e x ∈ squareSide lo hi t ↔ x ∈ squareSide lo hi s) :
    percolationMeasure p (SquareArm lo hi s)ᶜ =
      percolationMeasure p (SquareArm lo hi t)ᶜ := by
  have he := squareArm_pullback e h lo hi hsq s t hside
  calc
    _ = percolationMeasure p (pullback (edgeEquiv e h) ⁻¹' (SquareArm lo hi s)ᶜ) :=
      (pullback_measure p _ _).symm
    _ = _ := by rw [Set.preimage_compl, he]

def flip (c : ℤ) : Vertex ≃ Vertex where
  toFun v := (c - v.1, v.2)
  invFun v := (c - v.1, v.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

def swap : Vertex ≃ Vertex := Equiv.prodComm ℤ ℤ

theorem flip_adj (c : ℤ) (x y : Vertex) :
    latticeAdj (flip c x) (flip c y) ↔ latticeAdj x y := by
  have he : (c - x.1) - (c - y.1) = -(x.1 - y.1) := by ring
  simp only [latticeAdj, flip, Equiv.coe_fn_mk, he, Int.natAbs_neg]

theorem swap_adj (x y : Vertex) : latticeAdj (swap x) (swap y) ↔ latticeAdj x y := by
  simp [latticeAdj, swap, Nat.add_comm]

theorem flip_square (lo hi : ℤ) (x : Vertex) :
    flip (lo + hi) x ∈ square lo hi ↔ x ∈ square lo hi := by
  simp only [square, Set.mem_setOf_eq, flip, Equiv.coe_fn_mk]
  omega

theorem swap_square (lo hi : ℤ) (x : Vertex) : swap x ∈ square lo hi ↔ x ∈ square lo hi := by
  simp [square, swap]
  omega

theorem side_left_right (p : ℝ) (lo hi : ℤ) :
    percolationMeasure p (SquareArm lo hi 0)ᶜ = percolationMeasure p (SquareArm lo hi 1)ᶜ := by
  apply side_complement_measure_eq p (flip (lo + hi)) (flip_adj _) lo hi (flip_square _ _) 0 1
  intro x
  simp [squareSide, square, flip]
  omega

theorem side_left_bottom (p : ℝ) (lo hi : ℤ) :
    percolationMeasure p (SquareArm lo hi 0)ᶜ = percolationMeasure p (SquareArm lo hi 3)ᶜ := by
  apply side_complement_measure_eq p swap swap_adj lo hi (swap_square _ _) 0 3
  intro x
  simp [squareSide, square, swap]
  omega

theorem side_right_top (p : ℝ) (lo hi : ℤ) :
    percolationMeasure p (SquareArm lo hi 1)ᶜ = percolationMeasure p (SquareArm lo hi 2)ᶜ := by
  apply side_complement_measure_eq p swap swap_adj lo hi (swap_square _ _) 1 2
  intro x
  simp [squareSide, square, swap]
  omega

end Symmetry

/-- All four marginals are equal by actual iid-edge reindexing, reflection and
coordinate swap. Neither finite energy nor uniqueness is needed. -/
theorem square_side_complement_symmetry (p : ℝ) (lo hi : ℤ) (s t : Fin 4) :
    percolationMeasure p (SquareArm lo hi s)ᶜ =
      percolationMeasure p (SquareArm lo hi t)ᶜ := by
  have h (s : Fin 4) : percolationMeasure p (SquareArm lo hi s)ᶜ =
      percolationMeasure p (SquareArm lo hi 0)ᶜ := by
    fin_cases s
    · rfl
    · exact (Symmetry.side_left_right p lo hi).symm
    · exact ((Symmetry.side_left_right p lo hi).trans (Symmetry.side_right_top p lo hi)).symm
    · exact (Symmetry.side_left_bottom p lo hi).symm
  exact (h s).trans (h t).symm

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.square_side_complement_symmetry
