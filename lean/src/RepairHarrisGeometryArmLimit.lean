import RepairHarrisGeometryFKGData

open Set MeasureTheory Topology Filter
namespace Q23.RepairPercolation.Harris

/-- The square has only finitely many possible roots on each side. -/
theorem square_side_finite (lo hi : ℤ) (s : Fin 4) :
    (squareSide lo hi s).Finite := by
  apply (Set.finite_Icc ((lo, lo) : Vertex) (hi, hi)).subset
  intro v hv
  obtain ⟨hlo₁, hhi₁, hlo₂, hhi₂⟩ := hv.1
  exact ⟨⟨hlo₁, hlo₂⟩, ⟨hhi₁, hhi₂⟩⟩

/-- The canonical finite boxes form an increasing exhaustion of the lattice. -/
theorem arm_origin_boxes_mono : Monotone (fun m : ℕ => (originBoxVertices m : Set Vertex)) := by
  intro m n hmn v hv
  change v ∈ originBoxVertices n
  change v ∈ originBoxVertices m at hv
  simp only [originBoxVertices, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Icc] at hv ⊢
  omega

/-- Every finite set of lattice vertices fits in one of the canonical boxes. -/
theorem arm_finite_set_in_box (S : Set Vertex) (hS : S.Finite) :
    ∃ m : ℕ, S ⊆ (originBoxVertices m : Set Vertex) := by
  classical
  let m : ℕ := hS.toFinset.sup (fun v : Vertex => v.1.natAbs + v.2.natAbs)
  refine ⟨m, ?_⟩
  intro v hv
  have hmax : v.1.natAbs + v.2.natAbs ≤ m :=
    Finset.le_sup (f := fun v : Vertex => v.1.natAbs + v.2.natAbs)
      (hS.mem_toFinset.mpr hv)
  have hx : |v.1| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show v.1.natAbs ≤ m by omega)
  have hy : |v.2| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show v.2.natAbs ≤ m by omega)
  change v ∈ originBoxVertices m
  simpa only [originBoxVertices, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Icc] using
    And.intro (abs_le.mp hx) (abs_le.mp hy)

/-- Moving the escape boundary farther away can only remove cutoff arms. -/
theorem square_arm_cutoff_antitone (lo hi : ℤ) (s : Fin 4) :
    Antitone (SquareArmCutoff lo hi s) := by
  intro m n hmn ω hω
  obtain ⟨v, hv, w, hw, hconn⟩ := hω
  exact ⟨v, hv, w, fun hm => hw (arm_origin_boxes_mono hmn hm), hconn⟩

/-- Finite side-root compactness identifies escape at all finite scales with
an infinite exterior cluster from one fixed side root. -/
theorem square_arm_eq_iInter_cutoff (lo hi : ℤ) (s : Fin 4) :
    SquareArm lo hi s = ⋂ m : ℕ, SquareArmCutoff lo hi s m := by
  classical
  ext ω
  constructor
  · rintro ⟨v, hv, hinf⟩
    apply Set.mem_iInter.mpr
    intro m
    obtain ⟨w, hw, hout⟩ := hinf.exists_notMem_finset (originBoxVertices m)
    exact ⟨v, hv, w, hout, hw⟩
  · intro hall
    by_contra hno
    have hfinite (v : Vertex) (hv : v ∈ squareSide lo hi s) :
        (squareExteriorCluster lo hi ω v).Finite := by
      apply Set.not_infinite.mp
      intro hinf
      exact hno ⟨v, hv, hinf⟩
    let S : Set Vertex := ⋃ v ∈ squareSide lo hi s, squareExteriorCluster lo hi ω v
    have hS : S.Finite := (square_side_finite lo hi s).biUnion hfinite
    obtain ⟨m, hm⟩ := arm_finite_set_in_box S hS
    obtain ⟨v, hv, w, hout, hw⟩ := Set.mem_iInter.mp hall m
    exact hout (hm (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, hw⟩⟩))

/-- Complementation turns the decreasing arm approximation into an increasing
exhaustion. This uses the actual arm event, not a new surrogate definition. -/
theorem square_arm_compl_eq_iUnion_cutoff (lo hi : ℤ) (s : Fin 4) :
    (SquareArm lo hi s)ᶜ = ⋃ m : ℕ, (SquareArmCutoff lo hi s m)ᶜ := by
  rw [square_arm_eq_iInter_cutoff, Set.compl_iInter]

/-- Finite side-root pigeonhole and finite-box exhaustion identify the limiting
infinite-arm event; measure continuity gives this marginal limit. No FKG,
uniqueness, or infinite-cluster existence is assumed. -/
theorem square_arm_complement_limit (p : ℝ) (lo hi : ℤ) (s : Fin 4) :
    Tendsto (fun m : ℕ => (percolationMeasure p (SquareArmCutoff lo hi s m)ᶜ).toReal)
      atTop (𝓝 (percolationMeasure p (SquareArm lo hi s)ᶜ).toReal) := by
  have hmono : Monotone (fun m : ℕ => (SquareArmCutoff lo hi s m)ᶜ) := by
    intro m n hmn
    exact compl_subset_compl.mpr (square_arm_cutoff_antitone lo hi s hmn)
  have hmeasure := tendsto_measure_iUnion_atTop (μ := percolationMeasure p) hmono
  rw [← square_arm_compl_eq_iUnion_cutoff lo hi s] at hmeasure
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeasure

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.square_arm_complement_limit
