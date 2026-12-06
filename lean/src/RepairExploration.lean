import RepairExplorationPath
import RepairExplorationRevelation
import RepairExplorationFactor
import RepairExplorationPartition

open MeasureTheory
open scoped BigOperators
namespace Q23.RepairPercolation
namespace Exploration

/-- Finite cover, fixed-C product factorization and the exact cluster partition
produce ONE radius step. No random-endpoint independence and no BK premise. -/
theorem one_step_of_children
    (hcover : LastExitCover) (hfactor : FactorizationLaw)
    (hpartition : ClusterPartitionLaw) (hstationary : OpenStationarity)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset Vertex) (hroot : (0, 0) ∈ S) (L : ℕ) (hscale : ScaleFits S L)
    (r : ℕ) :
    percolationMeasure q (OpenConnection (0, 0) (r + L)) ≤
      ENNReal.ofReal (finiteSetPhi q S) * percolationMeasure q (OpenConnection (0, 0) r) := by
  classical
  let μ := percolationMeasure q
  let B := finiteSetBoundary S
  let Cs (xy : Vertex × Vertex) := S.powerset.filter (fun C => xy.1 ∈ C)
  let E (xy : Vertex × Vertex) (C : Finset Vertex) :=
    (clusterEvent S C ∩ bondOpen xy.1 xy.2) ∩ AvoidConnection C xy.2 r
  let t := μ (OpenConnection (0, 0) r)
  have htail (C : Finset Vertex) (y : Vertex) : μ (AvoidConnection C y r) ≤ t := by
    exact (measure_mono (avoid_connection_subset C y r)).trans_eq (hstationary q y r)
  have hterm (xy : Vertex × Vertex) (hxy : xy ∈ B) (C : Finset Vertex) (hC : C ∈ Cs xy) :
      μ (E xy C) ≤ μ (clusterEvent S C) * ENNReal.ofReal q * t := by
    have hb := finiteSetBoundary_mem S xy hxy
    have hCf := Finset.mem_filter.mp hC
    have hCs : C ⊆ S := Finset.mem_powerset.mp hCf.1
    have hf := hfactor q hq0 hq1 S C xy.1 xy.2 r hroot hCs hCf.2 hb.2.1 hb.2.2
    change μ (E xy C) = μ (clusterEvent S C) * ENNReal.ofReal q * μ (AvoidConnection C xy.2 r) at hf
    rw [hf]
    exact mul_le_mul_left' (htail C xy.2) _
  have hcoeff : ENNReal.ofReal (finiteSetPhi q S) =
      (∑ xy ∈ B, μ (RestrictedConnection S (0, 0) xy.1)) * ENNReal.ofReal q := by
    unfold finiteSetPhi
    rw [ENNReal.ofReal_mul hq0, ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
    simp only [ofReal_measureReal (measure_ne_top _ _)]
    exact mul_comm _ _
  have hsum : (∑ xy ∈ B, ∑ C ∈ Cs xy, μ (clusterEvent S C) * ENNReal.ofReal q * t) =
      ENNReal.ofReal (finiteSetPhi q S) * t := by
    calc
      _ = ∑ xy ∈ B, (∑ C ∈ Cs xy, μ (clusterEvent S C)) * ENNReal.ofReal q * t := by
        apply Finset.sum_congr rfl
        intro xy _
        rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ xy ∈ B, μ (RestrictedConnection S (0, 0) xy.1) * ENNReal.ofReal q * t := by
        apply Finset.sum_congr rfl
        intro xy _
        rw [hpartition q S hroot xy.1]
      _ = (∑ xy ∈ B, μ (RestrictedConnection S (0, 0) xy.1)) * ENNReal.ofReal q * t := by
        rw [Finset.sum_mul, Finset.sum_mul]
      _ = ENNReal.ofReal (finiteSetPhi q S) * t := by rw [hcoeff]
  calc
    μ (OpenConnection (0, 0) (r + L)) ≤ μ (⋃ xy ∈ B, ⋃ C ∈ Cs xy, E xy C) :=
      measure_mono (hcover S L r hroot hscale)
    _ ≤ ∑ xy ∈ B, μ (⋃ C ∈ Cs xy, E xy C) := measure_biUnion_finset_le B _
    _ ≤ ∑ xy ∈ B, ∑ C ∈ Cs xy, μ (E xy C) :=
      Finset.sum_le_sum (fun xy _ => measure_biUnion_finset_le (Cs xy) _)
    _ ≤ ∑ xy ∈ B, ∑ C ∈ Cs xy, μ (clusterEvent S C) * ENNReal.ofReal q * t :=
      Finset.sum_le_sum (fun xy hxy => Finset.sum_le_sum (fun C hC => hterm xy hxy C hC))
    _ = ENNReal.ofReal (finiteSetPhi q S) * t := hsum

/-- Actual smaller-child instantiation, not the desired all-k bound as input. -/
theorem one_step (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset Vertex) (hroot : (0, 0) ∈ S) (L : ℕ) (hscale : ScaleFits S L) (r : ℕ) :
    percolationMeasure q (OpenConnection (0, 0) (r + L)) ≤
      ENNReal.ofReal (finiteSetPhi q S) * percolationMeasure q (OpenConnection (0, 0) r) :=
  one_step_of_children last_cluster_exit_cover
    (revealed_bridge_tail_factor_of_support cluster_event_supported avoid_connection_supported)
    (cluster_partition_mass_of_support cluster_event_supported)
    openConnection_measure_translation q hq0 hq1 S hroot L hscale r

end Exploration

/-- [7] §2.1: finite revelation/last-exit/product factorization, then all-k
induction. φ<1 is consumed by the already-proved later scalar decay theorem;
this stronger geometric-k estimate itself needs only φ≥0. -/
theorem finite_set_exploration_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset Vertex) (hroot : (0, 0) ∈ S) (hphi : finiteSetPhi q S < 1) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ x : Vertex, ∀ k : ℕ,
      percolationMeasure q (OpenConnection x ((k + 1) * L)) ≤
        ENNReal.ofReal ((finiteSetPhi q S) ^ k) := by
  obtain ⟨L, hscale⟩ := Exploration.scale_exists S
  have hblock : ∀ k : ℕ,
      percolationMeasure q (OpenConnection (0, 0) ((k + 1) * L)) ≤
        ENNReal.ofReal ((finiteSetPhi q S)^k) := by
    intro k
    induction k with
    | zero => simpa using (MeasureTheory.prob_le_one :
        percolationMeasure q (OpenConnection (0, 0) L) ≤ 1)
    | succ k ih =>
      have heq : (k + 1 + 1) * L = (k + 1) * L + L := by ring
      change percolationMeasure q (OpenConnection (0, 0) ((k + 1 + 1) * L)) ≤ _
      rw [heq]
      calc
        _ ≤ ENNReal.ofReal (finiteSetPhi q S) *
            percolationMeasure q (OpenConnection (0, 0) ((k + 1) * L)) :=
          Exploration.one_step q hq0 hq1 S hroot L hscale ((k + 1) * L)
        _ ≤ ENNReal.ofReal (finiteSetPhi q S) * ENNReal.ofReal ((finiteSetPhi q S)^k) :=
          mul_le_mul_left' ih _
        _ = ENNReal.ofReal ((finiteSetPhi q S)^(k + 1)) := by
          rw [← ENNReal.ofReal_mul (finiteSetPhi_nonneg q hq0 S)]
          congr 1
          ring
  refine ⟨L, hscale.1, ?_⟩
  intro x k
  rw [Exploration.openConnection_measure_translation q x ((k + 1) * L)]
  exact hblock k

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.Exploration.one_step_of_children
#print axioms Q23.RepairPercolation.finite_set_exploration_bound
