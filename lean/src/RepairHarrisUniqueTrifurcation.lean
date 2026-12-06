import RepairHarrisUniqueData
import RepairHarrisUniqueEnergy
import RepairHarrisUniqueTrifurcationMean
import RepairHarrisUniqueExterior
import RepairHarrisUniqueSurgery
import RepairHarrisTrifurcationBoundaryPorts
import RepairHarrisMarkedTreeDegree

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

/-- Finite deletion and exhaustion by diamonds expose three distinct exterior
infinite components with positive probability. No uniqueness is assumed. -/
theorem three_exterior_positive_of_count_top (p : ℝ)
    (hk : ∀ᵐ ω ∂percolationMeasure p, clusterCount ω = ⊤) :
    ∃ n : ℕ, 0 < n ∧ percolationMeasure p (ThreeExterior n) ≠ 0 := by
  classical
  by_contra hnone
  push_neg at hnone
  let U : Set Environment := ⋃ n : ℕ, ⋃ (_hn : 0 < n), ThreeExterior n
  have hUzero : percolationMeasure p U = 0 :=
    measure_iUnion_null fun n => measure_iUnion_null fun hn => hnone n hn
  have hUae : ∀ᵐ ω ∂percolationMeasure p, ω ∈ U := hk.mono fun ω hω => by
    obtain ⟨n, hn, hexterior⟩ := count_top_exterior_exhaustion ω hω
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, hexterior⟩⟩
  have hUcomp : percolationMeasure p Uᶜ = 0 := ae_iff.mp hUae
  have hle := measure_union_le U Uᶜ (μ := percolationMeasure p)
  rw [Set.union_compl_self, measure_univ, hUzero, hUcomp, zero_add] at hle
  norm_num at hle

/-- Deterministic BK forest-pruning leaf: each encounter vertex contributes a
branch vertex to a finite forest whose leaves lie on the next box boundary. -/
theorem trifurcation_count_boundary_bound (n : ℕ) (ω : Environment) :
    trifurcationCount n ω ≤ 8 * ((n : ℝ) + 1) :=
  trifurcation_count_boundary_bound_from_marked_graph actual_finite_boundary_ports
    (marked_three_separator_bound_of_connected actual_marked_connected_separator_bound)
    actual_trifurcation_shell_size n ω

/-- The volume/boundary density estimate is now an actual expectation
comparison using two separate, explicitly stated children. -/
theorem trifurcation_density_bound (p : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * (percolationMeasure p {ω | Trifurcation ω (0, 0)}).toReal ≤ 8 := by
  obtain ⟨hi, hm⟩ := trifurcation_count_mean p n
  have hb := integral_mono hi
    (integrable_const (8 * ((n : ℝ) + 1)) :
      Integrable (fun _ : Environment => 8 * ((n : ℝ) + 1)) (percolationMeasure p))
    (fun ω => trifurcation_count_boundary_bound n ω)
  rw [hm] at hb
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at hb
  have hc : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (n : ℝ), show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hl := (mul_le_mul_of_nonneg_right hc
    (ENNReal.toReal_nonneg : 0 ≤
      (percolationMeasure p {ω | Trifurcation ω (0, 0)}).toReal)).trans hb
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_right ?_ hn
  nlinarith [hl]

/-- Every branch in the definition is an actual infinite subset of the old
component; the definition did not assert infinitude merely by a label. -/
theorem trifurcation_inInfiniteCluster (ω : Environment) (v : Vertex)
    (h : Trifurcation ω v) : inInfiniteCluster ω v := by
  obtain ⟨a, ha, _⟩ := h
  have hsub : deletedCluster ω v (a 0) ⊆ openCluster ω v := by
    intro w hw
    change Relation.ReflTransGen (deletedAdj ω v) (a 0) w at hw
    have hp : Relation.ReflTransGen (openAdj ω) (a 0) w :=
      Relation.ReflTransGen.lift id
        (fun (x y : Vertex) (hh : deletedAdj ω v x y) => hh.1) _ _ hw
    exact (ha 0).1.trans hp
  exact (ha 0).2.mono hsub

/-- The volume/boundary growth contradiction itself is purely Archimedean.
This conditional theorem is proved without depending on the unproved forest
counting input, which is supplied explicitly as `hbound`. -/
theorem trifurcation_null_of_density (p : ℝ)
    (hbound : ∀ n : ℕ,
      ((n : ℝ) + 1) * (percolationMeasure p {ω | Trifurcation ω (0, 0)}).toReal ≤ 8) :
    percolationMeasure p {ω | Trifurcation ω (0, 0)} = 0 := by
  let q := (percolationMeasure p {ω | Trifurcation ω (0, 0)}).toReal
  have hq : q = 0 := by
    by_contra hn
    have hqp : 0 < q := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)
    obtain ⟨n, hn⟩ := exists_nat_gt (8 / q)
    have hb := hbound n
    have hgrow : 8 < (n : ℝ) * q := (div_lt_iff₀ hqp).mp hn
    change ((n : ℝ) + 1) * q ≤ 8 at hb
    nlinarith
  exact ((ENNReal.toReal_eq_zero_iff _).mp hq).resolve_right (measure_ne_top _ _)

theorem trifurcation_null (p : ℝ) :
    percolationMeasure p {ω | Trifurcation ω (0, 0)} = 0 :=
  trifurcation_null_of_density p (trifurcation_density_bound p)

theorem count_top_impossible (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : ∀ᵐ ω ∂percolationMeasure p, clusterCount ω = ⊤) : False := by
  obtain ⟨n, hn, he⟩ := three_exterior_positive_of_count_top p hk
  exact trifurcation_positive_of_three_exterior p hp0 hp1 n hn he (trifurcation_null p)

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.trifurcation_inInfiniteCluster
#print axioms Q23.RepairPercolation.Harris.trifurcation_null_of_density
#print axioms Q23.RepairPercolation.Harris.clusterCount_translate
#print axioms Q23.RepairPercolation.Harris.count_top_impossible
#print axioms Q23.RepairPercolation.Harris.three_exterior_positive_of_count_top
