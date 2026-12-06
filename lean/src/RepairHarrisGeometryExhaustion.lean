import RepairHarrisGeometryExhaustionProbability

open Set MeasureTheory Filter Topology
namespace Q23.RepairPercolation.Harris

/-- The finite square together with the exterior clusters at every side root.
This concrete set is the cover used in the finite-deletion argument. -/
def squareExteriorCover (lo hi : ℤ) (ω : Environment) : Set Vertex :=
  square lo hi ∪ ⋃ s : Fin 4, ⋃ v ∈ squareSide lo hi s, squareExteriorCluster lo hi ω v

theorem exhaustion_square_finite (lo hi : ℤ) : (square lo hi).Finite := by
  apply (Set.finite_Icc ((lo, lo) : Vertex) (hi, hi)).subset
  intro v hv
  obtain ⟨hlo₁, hhi₁, hlo₂, hhi₂⟩ := hv
  exact ⟨⟨hlo₁, hlo₂⟩, ⟨hhi₁, hhi₂⟩⟩

/-- An actual nearest-neighbour edge leaving a closed integer square has its
inside endpoint on one of the four declared sides, including corners. -/
theorem square_exit_side (lo hi : ℤ) (x y : Vertex)
    (hx : x ∈ square lo hi) (hy : y ∉ square lo hi) (hxy : latticeAdj x y) :
    ∃ s : Fin 4, x ∈ squareSide lo hi s := by
  by_cases hleft : x.1 = lo
  · refine ⟨0, ?_⟩
    simpa [squareSide] using And.intro hx hleft
  by_cases hright : x.1 = hi
  · refine ⟨1, ?_⟩
    simpa [squareSide] using And.intro hx hright
  by_cases htop : x.2 = hi
  · refine ⟨2, ?_⟩
    simpa [squareSide] using And.intro hx htop
  by_cases hbottom : x.2 = lo
  · refine ⟨3, ?_⟩
    simpa [squareSide] using And.intro hx hbottom
  exfalso
  apply hy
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
  simp only [square, Set.mem_setOf_eq] at hx ⊢
  omega

/-- Finite-path induction gives the cover without invoking an infinite ray. -/
theorem open_cluster_inside_square_cover (lo hi : ℤ) (ω : Environment)
    (v : Vertex) (hv : v ∈ square lo hi) :
    openCluster ω v ⊆ squareExteriorCover lo hi ω := by
  classical
  intro w hw
  induction hw with
  | refl => exact Or.inl hv
  | @tail y z _hpath hstep ih =>
    by_cases hz : z ∈ square lo hi
    · exact Or.inl hz
    · right
      obtain ⟨hxy, hopen⟩ := hstep
      have hext : squareExteriorAdj lo hi ω y z :=
        ⟨⟨hxy, hopen⟩, fun hboth => hz hboth.2⟩
      by_cases hy : y ∈ square lo hi
      · obtain ⟨s, hs⟩ := square_exit_side lo hi y z hy hz hxy
        exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨y,
          Set.mem_iUnion.mpr ⟨hs, Relation.ReflTransGen.single hext⟩⟩⟩
      · rcases ih with hy' | hcovered
        · exact False.elim (hy hy')
        · obtain ⟨s, hcovered⟩ := Set.mem_iUnion.mp hcovered
          obtain ⟨u, hcovered⟩ := Set.mem_iUnion.mp hcovered
          obtain ⟨hu, hreach⟩ := Set.mem_iUnion.mp hcovered
          exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨u,
            Set.mem_iUnion.mpr ⟨hu, hreach.tail hext⟩⟩⟩

/-- In the absence of all four arms, the cover is a finite union of finite
sets; roots on each side are finite even for degenerate squares. -/
theorem square_exterior_cover_finite_of_miss (lo hi : ℤ) (ω : Environment)
    (hmiss : ω ∈ SquareMiss lo hi) : (squareExteriorCover lo hi ω).Finite := by
  apply (exhaustion_square_finite lo hi).union
  apply Set.finite_iUnion
  intro s
  apply (square_side_finite lo hi s).biUnion
  intro v hv
  apply Set.not_infinite.mp
  intro hinf
  exact Set.mem_iInter.mp hmiss s ⟨v, hv, hinf⟩

/-- An infinite root inside a square forces an infinite exterior cluster at
some boundary side. The probability-free subset form consumes only containment
of the finite observation box; it assumes no uniqueness or infinite ray. -/
theorem square_miss_inside_no_infinite (lo hi : ℤ) (n : ℕ)
    (hbox : (originBoxVertices n : Set Vertex) ⊆ square lo hi) :
    SquareMiss lo hi ⊆ NoInfiniteInBox n := by
  intro ω hmiss v hv hinf
  have hvsq : v ∈ square lo hi := hbox ((mem_originBoxVertices n v).mpr hv)
  exact hinf.not_finite ((square_exterior_cover_finite_of_miss lo hi ω hmiss).subset
    (open_cluster_inside_square_cover lo hi ω v hvsq))

/-- The same inner n-box is contained both in the primal square at scale n+1
and in the correctly staggered dual-label square at that scale. -/
theorem large_square_pair_contains_inner (n : ℕ) :
    ((originBoxVertices n : Set Vertex) ⊆
      square (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)) ∧
    ((originBoxVertices n : Set Vertex) ⊆
      square (-((n + 1 : ℕ) : ℤ)) (((n + 1 : ℕ) : ℤ) - 1)) := by
  constructor <;> intro v hv
  all_goals
    change v ∈ originBoxVertices n at hv
    simp only [originBoxVertices, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_Icc] at hv
    simp only [square, Set.mem_setOf_eq]
    omega

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.square_miss_inside_no_infinite
