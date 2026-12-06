import RepairHarrisGeometryArmLimit

open Set
namespace Q23.RepairPercolation.Harris

/-- A concrete finite enumeration of the edges internal to the one-step larger
cutoff box. Listing adjacent pairs and forgetting orientation gives real Edge
coordinates and requires no abstract finite-support premise. -/
noncomputable def squareCutoffEdges (m : ℕ) : Finset Edge := by
  classical
  let B := originBoxVertices (m + 1)
  let P := (B.product B).filter (fun xy : Vertex × Vertex => latticeAdj xy.1 xy.2)
  exact P.attach.image (fun xy =>
    edgeOfAdjacent xy.val.1 xy.val.2 (by
      have hx := Finset.mem_filter.mp xy.property
      exact hx.2))

/-- Extend the finite physical bits to an actual environment, setting every
other edge closed. -/
noncomputable def squareCutoffExtend (m : ℕ) (ξ : squareCutoffEdges m → Bool) :
    Environment := by
  classical
  exact fun e => if he : e ∈ squareCutoffEdges m then ξ ⟨e, he⟩ else false

theorem square_cutoff_extend_restrict (m : ℕ) (ω : Environment)
    (e : Edge) (he : e ∈ squareCutoffEdges m) :
    squareCutoffExtend m ((squareCutoffEdges m).restrict ω) e = ω e := by
  classical
  simp [squareCutoffExtend, he]

theorem square_cutoff_extend_monotone (m : ℕ) : Monotone (squareCutoffExtend m) := by
  classical
  intro ξ ζ h e
  simp only [squareCutoffExtend]
  split_ifs with he
  · exact h ⟨e, he⟩
  · exact le_rfl

/-- Nearest-neighbour geometry places a step from the cutoff box in the
one-step larger box. -/
theorem square_cutoff_neighbor_box (m : ℕ) (x y : Vertex)
    (hx : x ∈ (originBoxVertices m : Set Vertex)) (hxy : latticeAdj x y) :
    y ∈ (originBoxVertices (m + 1) : Set Vertex) := by
  have hdx : Int.natAbs (x.1 - y.1) ≤ 1 := by unfold latticeAdj at hxy; omega
  have hdy : Int.natAbs (x.2 - y.2) ≤ 1 := by unfold latticeAdj at hxy; omega
  have hdx' : |x.1 - y.1| ≤ (1 : ℤ) := by
    have hc : (Int.natAbs (x.1 - y.1) : ℤ) ≤ 1 := by exact_mod_cast hdx
    simpa only [Int.natCast_natAbs] using hc
  have hdy' : |x.2 - y.2| ≤ (1 : ℤ) := by
    have hc : (Int.natAbs (x.2 - y.2) : ℤ) ≤ 1 := by exact_mod_cast hdy
    simpa only [Int.natCast_natAbs] using hc
  have hdxBounds := abs_le.mp hdx'
  have hdyBounds := abs_le.mp hdy'
  change x ∈ originBoxVertices m at hx
  change y ∈ originBoxVertices (m + 1)
  simp only [originBoxVertices, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Icc] at hx ⊢
  omega

/-- The explicit adjacent-pair enumeration includes each actual edge whose
two endpoints lie in the larger box. -/
theorem square_cutoff_edge_mem_of_endpoints (m : ℕ) (x y : Vertex)
    (hx : x ∈ (originBoxVertices (m + 1) : Set Vertex))
    (hy : y ∈ (originBoxVertices (m + 1) : Set Vertex))
    (hxy : latticeAdj x y) : edgeOfAdjacent x y hxy ∈ squareCutoffEdges m := by
  classical
  dsimp only [squareCutoffEdges]
  refine Finset.mem_image.mpr ⟨⟨(x, y), ?_⟩, Finset.mem_attach _ _, ?_⟩
  · simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    exact ⟨⟨hx, hy⟩, hxy⟩
  · rfl

theorem square_cutoff_step_edge (m : ℕ) (x y : Vertex)
    (hx : x ∈ (originBoxVertices m : Set Vertex)) (hxy : latticeAdj x y) :
    edgeOfAdjacent x y hxy ∈ squareCutoffEdges m := by
  exact square_cutoff_edge_mem_of_endpoints m x y
    (arm_origin_boxes_mono (Nat.le_succ m) hx)
    (square_cutoff_neighbor_box m x y hx hxy) hxy

/-- Agreement on the finite edge set transports every step until and
including the first exit; the exterior-square restriction is unchanged. -/
theorem square_exterior_step_agreement (lo hi : ℤ) (m : ℕ) (ω η : Environment)
    (hagree : ∀ e ∈ squareCutoffEdges m, ω e = η e)
    (x y : Vertex) (hx : x ∈ (originBoxVertices m : Set Vertex))
    (hstep : squareExteriorAdj lo hi ω x y) : squareExteriorAdj lo hi η x y := by
  obtain ⟨⟨hxy, hopen⟩, houtside⟩ := hstep
  refine ⟨⟨hxy, ?_⟩, houtside⟩
  rw [← hagree _ (square_cutoff_step_edge m x y hx hxy)]
  exact hopen

/-- Transfer a finite exterior path until its first exit. The first branch
records an exit already reached; the second branch retains an inside endpoint
with a transported path. The start need not be inside the cutoff box. -/
theorem square_exterior_path_transfer (lo hi : ℤ) (m : ℕ) (ω η : Environment)
    (hagree : ∀ e ∈ squareCutoffEdges m, ω e = η e)
    (v w : Vertex) (hpath : Relation.ReflTransGen (squareExteriorAdj lo hi ω) v w) :
    (∃ z : Vertex, z ∉ (originBoxVertices m : Set Vertex) ∧
      Relation.ReflTransGen (squareExteriorAdj lo hi η) v z) ∨
    (w ∈ (originBoxVertices m : Set Vertex) ∧
      Relation.ReflTransGen (squareExteriorAdj lo hi η) v w) := by
  classical
  induction hpath with
  | refl =>
    by_cases hv : v ∈ (originBoxVertices m : Set Vertex)
    · exact Or.inr ⟨hv, .refl⟩
    · exact Or.inl ⟨v, hv, .refl⟩
  | @tail y z _ hstep ih =>
    rcases ih with hexit | ⟨hy, htrans⟩
    · exact Or.inl hexit
    · have hstep' := square_exterior_step_agreement lo hi m ω η hagree y z hy hstep
      have hpath' := htrans.tail hstep'
      by_cases hz : z ∈ (originBoxVertices m : Set Vertex)
      · exact Or.inr ⟨hz, hpath'⟩
      · exact Or.inl ⟨z, hz, hpath'⟩

theorem square_cutoff_transport (lo hi : ℤ) (s : Fin 4) (m : ℕ)
    (ω η : Environment) (hagree : ∀ e ∈ squareCutoffEdges m, ω e = η e) :
    ω ∈ SquareArmCutoff lo hi s m → η ∈ SquareArmCutoff lo hi s m := by
  rintro ⟨v, hv, w, hw, hpath⟩
  obtain ⟨z, hz, htrans⟩ | ⟨hinside, _⟩ :=
    square_exterior_path_transfer lo hi m ω η hagree v w hpath
  · exact ⟨v, hv, z, hz, htrans⟩
  · exact False.elim (hw hinside)

/-- First exit permits comparing the actual cutoff events using only the
listed finite coordinates, even when the side root starts outside the box. -/
theorem square_cutoff_agreement (lo hi : ℤ) (s : Fin 4) (m : ℕ)
    (ω η : Environment)
    (hagree : ∀ e ∈ squareCutoffEdges m, ω e = η e) :
    ω ∈ SquareArmCutoff lo hi s m ↔ η ∈ SquareArmCutoff lo hi s m := by
  exact ⟨square_cutoff_transport lo hi s m ω η hagree,
    square_cutoff_transport lo hi s m η ω (fun e he => (hagree e he).symm)⟩

/-- Exterior geometry is fixed; increasing the physical Bool coordinates
preserves every one-edge exterior connection. -/
theorem square_exterior_adj_monotone (lo hi : ℤ) {ω η : Environment}
    (hωη : ω ≤ η) : squareExteriorAdj lo hi ω ≤ squareExteriorAdj lo hi η := by
  rintro x y ⟨⟨hxy, hopen⟩, houtside⟩
  refine ⟨⟨hxy, ?_⟩, houtside⟩
  apply Bool.eq_true_of_true_le
  simpa only [hopen] using hωη (edgeOfAdjacent x y hxy)

/-- Opening further edges preserves each actual exterior cutoff connection. -/
theorem square_cutoff_monotone (lo hi : ℤ) (s : Fin 4) (m : ℕ)
    {ω η : Environment} (hωη : ω ≤ η) :
    ω ∈ SquareArmCutoff lo hi s m → η ∈ SquareArmCutoff lo hi s m := by
  rintro ⟨v, hv, w, hw, hpath⟩
  exact ⟨v, hv, w, hw,
    Relation.ReflTransGen.mono (square_exterior_adj_monotone lo hi hωη) v w hpath⟩

/-- First exit from the cutoff box gives a common finite-coordinate
representation of all four non-arm events. The representing sets are genuinely
decreasing in the physical edge bits; no correlation conclusion is assumed. -/
theorem square_cutoff_finite_lower_representation (lo hi : ℤ) (m : ℕ) :
    ∃ I : Finset Edge, ∃ A : Fin 4 → Set (I → Bool),
      (∀ s, IsLowerSet (A s)) ∧
      ∀ s, (SquareArmCutoff lo hi s m)ᶜ = I.restrict ⁻¹' A s := by
  refine ⟨squareCutoffEdges m,
    fun s => {ξ | squareCutoffExtend m ξ ∉ SquareArmCutoff lo hi s m}, ?_, ?_⟩
  · intro s ξ ζ hζξ hξ hζ
    exact hξ (square_cutoff_monotone lo hi s m
      (square_cutoff_extend_monotone m hζξ) hζ)
  · intro s
    ext ω
    exact not_congr (square_cutoff_agreement lo hi s m ω
      (squareCutoffExtend m ((squareCutoffEdges m).restrict ω))
      (fun e he => (square_cutoff_extend_restrict m ω e he).symm))

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.square_cutoff_finite_lower_representation
