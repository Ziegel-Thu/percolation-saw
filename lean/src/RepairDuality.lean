import RepairDualityCore
import RepairDualCoverOddRay
import RepairDualCoverBothRays
import RepairDualCoverWalkAdapter

open MeasureTheory
open scoped BigOperators
namespace Q23.RepairPercolation

/-- The exact planar dual obstruction follows from parity of the finite
boundary around a finite open-closed cover and the actual closed dual walk. -/
theorem dual_obstruction_of_finite_cover (ω : Environment) (L : ℕ) (hL : 1 ≤ L)
    (hcover : FiniteOpenCover ω L) : ω ∈ DualObstruction L :=
  dual_obstruction_of_finite_cover_from_ray_parity actual_cover_boundary_inventory
    actual_cover_boundary_both_rays actual_cover_boundary_walk_adapter ω L hL hcover

/-- Deterministic planar-dual boundary dependency for A: if all clusters meeting
the finite box are finite, their union has a closed outer dual circuit around
that box, which witnesses the displayed large dual connection. Still pending;
no planar separation or circuit extraction is installed as an axiom. -/
theorem finite_cluster_dual_obstruction (ω : Environment) (L : ℕ) (hL : 1 ≤ L) :
    ω ∈ NoInfiniteInBox L → ω ∈ DualObstruction L := by
  intro hno
  exact dual_obstruction_of_finite_cover ω L hL (finite_open_cover_of_no_infinite ω L hno)

/-- The actual origin-box lattice count, including radius zero. -/
private lemma originBoxVertices_card (m : ℕ) : (originBoxVertices m).card = (2 * m + 1)^2 := by
  have hi : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by
    have he : (m : ℤ) + 1 - -(m : ℤ) = ((2 * m + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, Int.toNat_natCast]
  simp only [originBoxVertices, Finset.product_eq_sprod, Finset.card_product, Int.card_Icc, hi, pow_two]

/-- Finite union bound at one radius, without measurability or independence assumptions. -/
private lemma dual_radius_union_measure (p C c : ℝ) (r : ℕ)
    (hdecay : ∀ x : Vertex, percolationMeasure p (ClosedDualConnection x r) ≤
      ENNReal.ofReal (C * Real.exp (-c * (r : ℝ)))) :
    percolationMeasure p (⋃ x ∈ originBoxVertices (2 * r + 4), ClosedDualConnection x r) ≤
      ENNReal.ofReal (((originBoxVertices (2 * r + 4)).card : ℝ) * (C * Real.exp (-c * (r : ℝ)))) := by
  classical
  calc
    _ ≤ ∑ x ∈ originBoxVertices (2 * r + 4), percolationMeasure p (ClosedDualConnection x r) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ originBoxVertices (2 * r + 4), ENNReal.ofReal (C * Real.exp (-c * (r : ℝ))) :=
      Finset.sum_le_sum fun x _ => hdecay x
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (p := ((originBoxVertices (2 * r + 4)).card : ℝ)) (by positivity),
        ENNReal.ofReal_natCast]

/-- Every obstruction has a radius L+k and a starting point in its finite box. -/
private lemma dual_obstruction_countable_cover (L : ℕ) : DualObstruction L ⊆
    ⋃ k : ℕ, ⋃ x ∈ originBoxVertices (2 * (L + k) + 4), ClosedDualConnection x (L + k) := by
  intro ω hω
  obtain ⟨r, hLr, x, hx, hconn⟩ := hω
  let k := r - L
  have hr : L + k = r := by dsimp [k]; omega
  refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩
  · apply (mem_originBoxVertices _ _).mpr
    simpa only [hr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hx
  · simpa only [hr] using hconn

/-- The polynomially weighted exponential tail is summable. -/
private lemma dual_obstruction_weight_summable (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * Real.exp (-c * (k : ℝ))) := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul 2 hc
  have hs1 := (summable_nat_add_iff 1).mpr hs
  have hs2 := hs1.mul_left (Real.exp c)
  apply hs2.congr
  intro k
  simp only [Nat.cast_add, Nat.cast_one]
  rw [mul_comm (Real.exp c), mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Bound one radius by the product of a leading L factor and a summable k factor. -/
private lemma dual_obstruction_term_bound (C c : ℝ) (hC : 0 < C) (L k : ℕ) :
    (((originBoxVertices (2 * (L + k) + 4)).card : ℝ) *
      (C * Real.exp (-c * ((L + k : ℕ) : ℝ)))) ≤
    (81 * C * ((L : ℝ) + 1)^2 * Real.exp (-c * (L : ℝ))) *
      (((k : ℝ) + 1)^2 * Real.exp (-c * (k : ℝ))) := by
  have hcard : ((originBoxVertices (2 * (L + k) + 4)).card : ℝ) ≤
      81 * (((L : ℝ) + 1) * ((k : ℝ) + 1)) ^ 2 := by
    rw [originBoxVertices_card]
    push_cast
    have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hab : 4 * ((L : ℝ) + (k : ℝ)) + 9 ≤
        9 * (((L : ℝ) + 1) * ((k : ℝ) + 1)) := by nlinarith [mul_nonneg hL hk]
    have hsq := pow_le_pow_left₀ (show 0 ≤ 4 * ((L : ℝ) + (k : ℝ)) + 9 by positivity) hab 2
    nlinarith [hsq]
  calc
    _ ≤ (81 * (((L : ℝ) + 1) * ((k : ℝ) + 1)) ^ 2) *
        (C * Real.exp (-c * ((L + k : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      have he : -c * ((L + k : ℕ) : ℝ) = -c * (L : ℝ) + -c * (k : ℝ) := by push_cast; ring
      rw [he, Real.exp_add]
      ring

/-- Countable union bound, finite-box lattice count, and exponential-series
absorption. This is a conditional measure estimate, not the subcritical theorem. -/
theorem dual_obstruction_measure_decay (p : ℝ) (hdecay : ClosedDualDecayBound p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 1 ≤ L →
      percolationMeasure p (DualObstruction L) ≤
        ENNReal.ofReal (C * ((L : ℝ) + 1) ^ 2 * Real.exp (-c * (L : ℝ))) := by
  obtain ⟨C, c, hC, hc, hdecay⟩ := hdecay
  let w : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ 2 * Real.exp (-c * (k : ℝ))
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hs : Summable w := dual_obstruction_weight_summable c hc
  let S : ℝ := ∑' k, w k
  have hS : 0 ≤ S := tsum_nonneg hw
  let C' : ℝ := 81 * C * (S + 1)
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', c, hC', hc, ?_⟩
  intro L hL
  let A : ℝ := 81 * C * ((L : ℝ) + 1)^2 * Real.exp (-c * (L : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hterm (k : ℕ) :
      percolationMeasure p (⋃ x ∈ originBoxVertices (2 * (L + k) + 4), ClosedDualConnection x (L + k)) ≤
        ENNReal.ofReal (A * w k) := by
    apply (dual_radius_union_measure p C c (L + k) (fun x => hdecay x (L + k) (by omega))).trans
    exact ENNReal.ofReal_le_ofReal (dual_obstruction_term_bound C c hC L k)
  calc
    percolationMeasure p (DualObstruction L)
        ≤ percolationMeasure p (⋃ k : ℕ, ⋃ x ∈ originBoxVertices (2 * (L + k) + 4),
            ClosedDualConnection x (L + k)) := measure_mono (dual_obstruction_countable_cover L)
    _ ≤ ∑' k : ℕ, percolationMeasure p (⋃ x ∈ originBoxVertices (2 * (L + k) + 4),
          ClosedDualConnection x (L + k)) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (A * w k) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal A * ∑' k : ℕ, ENNReal.ofReal (w k) := by
      simp_rw [ENNReal.ofReal_mul hA, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (A * S) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hw hs, ← ENNReal.ofReal_mul hA]
    _ ≤ ENNReal.ofReal (A * (S + 1)) := ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = _ := by congr 1; dsimp [A, C']; ring


/-- Actual A-side combination of deterministic planar obstruction and the
conditional probabilistic union estimate. -/
theorem box_failure_bound_of_dual_decay (p : ℝ) (hdecay : ClosedDualDecayBound p) :
    BoxFailureDecayBound p := by
  obtain ⟨C, c, hC, hc, h⟩ := dual_obstruction_measure_decay p hdecay
  refine ⟨C, c, hC, hc, ?_⟩
  intro L hL
  exact (MeasureTheory.measure_mono (fun ω hω => finite_cluster_dual_obstruction ω L hL hω)).trans
    (h L hL)

end Q23.RepairPercolation

#print axioms Q23.RepairPercolation.mem_originBoxVertices
#print axioms Q23.RepairPercolation.finite_open_cover_of_no_infinite
#print axioms Q23.RepairPercolation.dualEdge
#print axioms Q23.RepairPercolation.dual_obstruction_measure_decay
#print axioms Q23.RepairPercolation.box_failure_bound_of_dual_decay
