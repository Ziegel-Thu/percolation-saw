import RepairDuality
import HardCounting
import RepairTranslation

namespace Q23.RepairPercolation

/-- Ordinary actual open lattice connection beyond r, at subcritical law q. -/
def OpenConnection (x : Vertex) (r : ℕ) : Set Environment :=
  {ω | ∃ n : ℕ, ∃ γ : SAW x n, isOpenWalk ω γ ∧
    γ.vertices (Fin.last n) ∉ box x (r : ℝ)}

/-- All vertices of the finite restricted connecting path remain in S. -/
def RestrictedConnection (S : Finset Vertex) (x y : Vertex) : Set Environment :=
  {ω | x ∈ S ∧ y ∈ S ∧
    Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ openAdj ω u v) x y}

/-- A genuine boundary edge is oriented from its UNIQUE endpoint in S to its
endpoint outside S, so the unoriented edge is counted once. -/
noncomputable def finiteSetBoundary (S : Finset Vertex) : Finset (Vertex × Vertex) := by
  classical
  exact S.biUnion fun x =>
    (((Q23.foundationP2_neighbors_finite x).toFinset).filter fun y => y ∉ S).image fun y => (x, y)

/-- The Duminil-Copin–Tassion quantity φ_q(S), equation (1.1): actual finite
restricted-connection probabilities summed over actual boundary lattice edges. -/
noncomputable def finiteSetPhi (q : ℝ) (S : Finset Vertex) : ℝ :=
  q * ∑ xy ∈ finiteSetBoundary S,
    (percolationMeasure q).real (RestrictedConnection S (0, 0) xy.1)

theorem finiteSetPhi_nonneg (q : ℝ) (hq : 0 ≤ q) (S : Finset Vertex) :
    0 ≤ finiteSetPhi q S := by
  unfold finiteSetPhi
  apply mul_nonneg hq
  exact Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)

end Q23.RepairPercolation
