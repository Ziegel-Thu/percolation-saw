import RepairPercolationData

/-! The dual vertex (i,j) represents the center of the primal plaquette with
lower-left corner (i,j). A dual edge is open exactly when its crossing primal
edge is closed. All events below refer to actual lattice walks and edge bits. -/
open MeasureTheory
open scoped BigOperators

namespace Q23.RepairPercolation

private def horizontalEdge (a : Vertex) : Edge :=
  edgeOfAdjacent a (a.1 + 1, a.2) (by
    simp [latticeAdj, show a.1 - (a.1 + 1) = -1 by omega])

private def verticalEdge (a : Vertex) : Edge :=
  edgeOfAdjacent a (a.1, a.2 + 1) (by
    simp [latticeAdj, show a.2 - (a.2 + 1) = -1 by omega])

/-- The edge between the two incident plaquettes of a primal nearest-neighbor
edge. The symmetric formula also has a total extension to arbitrary pairs. -/
private def dualEdgeForPair (x y : Vertex) : Edge :=
  if x.1 = y.1 then horizontalEdge (min x.1 y.1 - 1, min x.2 y.2)
  else verticalEdge (min x.1 y.1, min x.2 y.2 - 1)

/-- The actual edge crossing e, expressed in integer plaquette coordinates. -/
def dualEdge (e : Edge) : Edge :=
  Sym2.lift ⟨dualEdgeForPair, by
    intro x y
    simp only [dualEdgeForPair, min_comm, eq_comm]⟩ e.val

/-- The crossing edge of a horizontal edge is vertical. -/
theorem dual_horizontal (a : Vertex) :
    dualEdge (horizontalEdge a) = verticalEdge (a.1, a.2 - 1) := by
  simp [dualEdge, horizontalEdge, edgeOfAdjacent, dualEdgeForPair]

/-- The crossing edge of a vertical edge is horizontal. -/
theorem dual_vertical (a : Vertex) :
    dualEdge (verticalEdge a) = horizontalEdge (a.1 - 1, a.2) := by
  simp [dualEdge, verticalEdge, edgeOfAdjacent, dualEdgeForPair]

/-- Every nearest-neighbour edge has one of the two geometric orientations. -/
theorem edge_cases (e : Edge) :
    (∃ a : Vertex, e = horizontalEdge a) ∨ (∃ a : Vertex, e = verticalEdge a) := by
  rcases e with ⟨e, ⟨x₁, x₂⟩, ⟨y₁, y₂⟩, h, rfl⟩
  change Int.natAbs (x₁ - y₁) + Int.natAbs (x₂ - y₂) = 1 at h
  have hxNat : Int.natAbs (x₁ - y₁) ≤ 1 := by omega
  have hyNat : Int.natAbs (x₂ - y₂) ≤ 1 := by omega
  have hx : |x₁ - y₁| ≤ (1 : ℤ) := by
    have hh : (Int.natAbs (x₁ - y₁) : ℤ) ≤ 1 := by exact_mod_cast hxNat
    simpa only [Int.natCast_natAbs] using hh
  have hy : |x₂ - y₂| ≤ (1 : ℤ) := by
    have hh : (Int.natAbs (x₂ - y₂) : ℤ) ≤ 1 := by exact_mod_cast hyNat
    simpa only [Int.natCast_natAbs] using hh
  have hxb := abs_le.mp hx
  have hyb := abs_le.mp hy
  have hnot : x₁ ≠ y₁ ∨ x₂ ≠ y₂ := by
    by_contra hn
    push Not at hn
    simp [hn.1, hn.2] at h
  have hnotboth : x₁ ≠ y₁ → x₂ = y₂ := by
    intro hne
    have hz : x₁ - y₁ ≠ 0 := by omega
    have hp : 0 < Int.natAbs (x₁ - y₁) := Int.natAbs_pos.mpr hz
    have hyz : Int.natAbs (x₂ - y₂) = 0 := by omega
    have hyz' := Int.natAbs_eq_zero.mp hyz
    omega
  have hc : (y₁ = x₁ + 1 ∧ y₂ = x₂) ∨ (x₁ = y₁ + 1 ∧ y₂ = x₂) ∨
      (y₂ = x₂ + 1 ∧ y₁ = x₁) ∨ (x₂ = y₂ + 1 ∧ y₁ = x₁) := by
    by_cases hx : x₁ = y₁
    · rcases hnot with hne | hne
      · exact False.elim (hne hx)
      · omega
    · have heq := hnotboth hx
      omega
  rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left; refine ⟨(x₁, x₂), ?_⟩
    apply Subtype.ext
    simp only [horizontalEdge, edgeOfAdjacent]
    rw [h₁, h₂]
  · left; refine ⟨(y₁, y₂), ?_⟩
    apply Subtype.ext
    simp only [horizontalEdge, edgeOfAdjacent]
    rw [h₁, h₂]
    exact Sym2.eq_swap
  · right; refine ⟨(x₁, x₂), ?_⟩
    apply Subtype.ext
    simp only [verticalEdge, edgeOfAdjacent]
    rw [h₁, h₂]
  · right; refine ⟨(y₁, y₂), ?_⟩
    apply Subtype.ext
    simp only [verticalEdge, edgeOfAdjacent]
    rw [h₁, h₂]
    exact Sym2.eq_swap

/-- Crossing twice translates both edge endpoints by (-1,-1). -/
theorem dual_twice (e : Edge) :
    (dualEdge (dualEdge e)).val = Sym2.map (fun a : Vertex => (a.1 - 1, a.2 - 1)) e.val := by
  rcases edge_cases e with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [dual_horizontal, dual_vertical]
    simp [horizontalEdge, edgeOfAdjacent, Sym2.map_mk]
  · rw [dual_vertical, dual_horizontal]
    simp [verticalEdge, edgeOfAdjacent, Sym2.map_mk]

theorem dual_injective : Function.Injective dualEdge := by
  intro e f h
  apply Subtype.ext
  have hh : Sym2.map (fun a : Vertex => (a.1 - 1, a.2 - 1)) e.val =
      Sym2.map (fun a : Vertex => (a.1 - 1, a.2 - 1)) f.val := by
    rw [← dual_twice, ← dual_twice, h]
  have hh' := congrArg (Sym2.map (fun a : Vertex => (a.1 + 1, a.2 + 1))) hh
  rw [Sym2.map_map, Sym2.map_map] at hh'
  have hid : (fun a : Vertex => (a.1 + 1, a.2 + 1)) ∘
      (fun a : Vertex => (a.1 - 1, a.2 - 1)) = id := by
    funext a
    ext <;> simp
  simpa only [hid, Sym2.map_id', id_eq] using hh'

theorem dual_surjective : Function.Surjective dualEdge := by
  intro e
  rcases edge_cases e with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · refine ⟨verticalEdge (a.1 + 1, a.2), ?_⟩
    simp [dual_vertical]
  · refine ⟨horizontalEdge (a.1, a.2 + 1), ?_⟩
    simp [dual_horizontal]

/-- The equivalence is specifically the physical crossing-edge map `dualEdge`. -/
noncomputable def dualEdgeEquiv : Edge ≃ Edge :=
  Equiv.ofBijective dualEdge ⟨dual_injective, dual_surjective⟩

/-- Every traversed dual edge crosses a closed original edge. -/
def isClosedDualWalk (ω : Environment) {x : Vertex} {n : ℕ} (γ : SAW x n) : Prop :=
  ∀ d ∈ walkEdges γ, ∃ e : Edge, ω e = false ∧ dualEdge e = d

/-- A specified dual vertex has a closed-primal-edge connection beyond radius r. -/
def ClosedDualConnection (x : Vertex) (r : ℕ) : Set Environment :=
  {ω | ∃ n : ℕ, ∃ γ : SAW x n, isClosedDualWalk ω γ ∧
    γ.vertices (Fin.last n) ∉ box x (r : ℝ)}

/-- Precise shared statistical input: exponential decay for the actual dual
model at closed-edge parameter 1-p, with constants uniform over dual vertices. -/
def ClosedDualDecayBound (p : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : Vertex, ∀ r : ℕ, 1 ≤ r →
    percolationMeasure p (ClosedDualConnection x r) ≤
      ENNReal.ofReal (C * Real.exp (-c * (r : ℝ)))

/-- A large closed dual connection whose starting vertex is within a comparable
box of the origin. This countable union has only O(r²) candidates at scale r. -/
def DualObstruction (L : ℕ) : Set Environment :=
  {ω | ∃ r : ℕ, L ≤ r ∧ ∃ x : Vertex,
    x ∈ box (0, 0) (2 * (r : ℝ) + 4) ∧ ω ∈ ClosedDualConnection x r}

/-- The actual finite set of lattice vertices in the origin box. -/
noncomputable def originBoxVertices (L : ℕ) : Finset Vertex :=
  (Finset.Icc (-(L : ℤ)) (L : ℤ)).product (Finset.Icc (-(L : ℤ)) (L : ℤ))

theorem mem_originBoxVertices (L : ℕ) (v : Vertex) :
    v ∈ originBoxVertices L ↔ v ∈ box (0, 0) (L : ℝ) := by
  rcases v with ⟨vx, vy⟩
  simp only [originBoxVertices, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc,
    box, Set.mem_setOf_eq, Int.cast_zero, sub_zero]
  constructor
  · rintro ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
    exact ⟨abs_le.mpr ⟨by exact_mod_cast hx₁, by exact_mod_cast hx₂⟩,
      abs_le.mpr ⟨by exact_mod_cast hy₁, by exact_mod_cast hy₂⟩⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨by exact_mod_cast (abs_le.mp hx).1, by exact_mod_cast (abs_le.mp hx).2⟩,
      ⟨by exact_mod_cast (abs_le.mp hy).1, by exact_mod_cast (abs_le.mp hy).2⟩⟩

/-- A finite union of finite open clusters, containing the whole box and
closed under all actual open-neighbour steps. No planar boundary is assumed. -/
def FiniteOpenCover (ω : Environment) (L : ℕ) : Prop :=
  ∃ S : Finset Vertex,
    (∀ v : Vertex, v ∈ box (0, 0) (L : ℝ) → v ∈ S) ∧
    ∀ x ∈ S, ∀ y : Vertex, openAdj ω x y → y ∈ S

/-- The elementary finite-cluster part of the A-side planar obstruction.
Actual finite union, not a compactness or infinite-ray axiom. -/
theorem finite_open_cover_of_no_infinite (ω : Environment) (L : ℕ)
    (hno : ω ∈ NoInfiniteInBox L) : FiniteOpenCover ω L := by
  classical
  let B := originBoxVertices L
  let U : Set Vertex := ⋃ v ∈ (↑B : Set Vertex), openCluster ω v
  have hU : U.Finite := by
    apply B.finite_toSet.biUnion
    intro v hv
    by_contra hfinite
    exact hno v ((mem_originBoxVertices L v).mp hv) hfinite
  refine ⟨hU.toFinset, ?_, ?_⟩
  · intro v hv
    apply (hU.mem_toFinset).mpr
    exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr
      ⟨(mem_originBoxVertices L v).mpr hv, Relation.ReflTransGen.refl⟩⟩
  · intro x hx y hxy
    have hxU := (hU.mem_toFinset).mp hx
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hxU
    obtain ⟨hvB, hvx⟩ := Set.mem_iUnion.mp hv
    apply (hU.mem_toFinset).mpr
    exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hvB, hvx.tail hxy⟩⟩

end Q23.RepairPercolation
