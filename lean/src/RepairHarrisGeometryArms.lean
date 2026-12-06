import RepairHarrisGeometrySymmetry
import RepairHarrisGeometryFKG
import RepairHarrisGeometryExhaustion

open Set MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace Q23.RepairPercolation.Harris

/-- Exhaustion and finite deletion expose an exterior infinite arm on some side
of each sufficiently large primal and staggered dual-coordinate box. -/
theorem large_square_miss_small (p : ℝ)
    (ha : ∀ᵐ ω ∂percolationMeasure p, ω ∈ AnyInfinite)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧
      (percolationMeasure p (SquareMiss (-(n : ℤ)) n)).toReal < δ ∧
      (percolationMeasure p (SquareMiss (-(n : ℤ)) (n - 1))).toReal < δ := by
  obtain ⟨n, hn⟩ := no_infinite_box_small p ha δ hδ
  obtain ⟨hprimal, hstaggered⟩ := large_square_pair_contains_inner n
  refine ⟨n + 1, Nat.succ_pos n, ?_, ?_⟩
  · exact (measureReal_mono (square_miss_inside_no_infinite _ _ n hprimal)).trans_lt hn
  · exact (measureReal_mono (square_miss_inside_no_infinite _ _ n hstaggered)).trans_lt hn

/- The side-marginal symmetry is proved, using actual product-law edge
reindexing, in RepairHarrisGeometrySymmetry (not assumed as a law here). -/

/- Same-colour correlation is composed from explicit finite-distance cylinder
approximants in RepairHarrisGeometryFKG. The finite-support, finite-product FKG,
and probability-limit inputs have all been proved without extra axioms. -/

/-- The square-root trick, including the exact fourth power, is ordinary real
arithmetic after the separate product-law symmetry and FKG inputs. -/
theorem small_side_complement (p : ℝ) (lo hi : ℤ) (s : Fin 4)
    (hm : (percolationMeasure p (SquareMiss lo hi)).toReal < (1 / 8 : ℝ) ^ 4) :
    percolationMeasure p (SquareArm lo hi s)ᶜ < (1 / 8 : ℝ≥0∞) := by
  let q := (percolationMeasure p (SquareArm lo hi s)ᶜ).toReal
  have hsym (t : Fin 4) : (percolationMeasure p (SquareArm lo hi t)ᶜ).toReal = q :=
    congrArg ENNReal.toReal (square_side_complement_symmetry p lo hi t s)
  have hfkg := square_side_complements_fkg p lo hi
  simp only [hsym, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hfkg
  have hq4 : q ^ 4 < (1 / 8 : ℝ) ^ 4 := hfkg.trans_lt hm
  have hq : q < 1 / 8 := (pow_lt_pow_iff_left₀ ENNReal.toReal_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by decide : (4 : ℕ) ≠ 0)).mp hq4
  calc
    percolationMeasure p (SquareArm lo hi s)ᶜ = ENNReal.ofReal q :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ < ENNReal.ofReal (1 / 8) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hq
    _ = (1 / 8 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
      norm_num

theorem half_many_arms_of_ae_any
    (ha : ∀ᵐ ω ∂percolationMeasure (1 / 2), ω ∈ AnyInfinite) :
    ∃ n : ℕ, 0 < n ∧ ∀ s : Fin 4,
      percolationMeasure (1 / 2) (SquareArm (-(n : ℤ)) n s)ᶜ < 1 / 8 ∧
      percolationMeasure (1 / 2) (SquareArm (-(n : ℤ)) (n - 1) s)ᶜ < 1 / 8 := by
  obtain ⟨n, hn, hp, hd⟩ := large_square_miss_small (1 / 2) ha ((1 / 8 : ℝ) ^ 4)
    (by norm_num)
  exact ⟨n, hn, fun s => ⟨small_side_complement _ _ _ s hp,
    small_side_complement _ _ _ s hd⟩⟩

/-- A union bound suffices for the mixed primal/dual gluing; FKG is used only
upstream for four same-colour complements, never on mixed increasing events. -/
theorem four_events_inter_nonzero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B C D : Set X)
    (hA : μ Aᶜ < 1 / 8) (hB : μ Bᶜ < 1 / 8)
    (hC : μ Cᶜ < 1 / 8) (hD : μ Dᶜ < 1 / 8) : μ (A ∩ B ∩ C ∩ D) ≠ 0 := by
  have hab : μ Aᶜ + μ Bᶜ < (1 / 4 : ℝ≥0∞) := by
    calc
      _ < (1 / 8 : ℝ≥0∞) + 1 / 8 := by gcongr
      _ = 1 / 4 := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num
  have hcd : μ Cᶜ + μ Dᶜ < (1 / 4 : ℝ≥0∞) := by
    calc
      _ < (1 / 8 : ℝ≥0∞) + 1 / 8 := by gcongr
      _ = 1 / 4 := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num
  have hsum : μ Aᶜ + μ Bᶜ + (μ Cᶜ + μ Dᶜ) < (1 : ℝ≥0∞) := by
    calc
      _ < (1 / 4 : ℝ≥0∞) + 1 / 4 := by gcongr
      _ < 1 := by
        apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num
  have hcomp : μ (A ∩ B ∩ C ∩ D)ᶜ < 1 := by
    rw [Set.compl_inter, Set.compl_inter, Set.compl_inter]
    apply lt_of_le_of_lt (measure_union_le _ _) _
    apply lt_of_le_of_lt (add_le_add (measure_union_le _ _) le_rfl) _
    apply lt_of_le_of_lt (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl) _
    simpa only [add_assoc] using hsum
  intro hz
  have h := measure_union_le (A ∩ B ∩ C ∩ D) (A ∩ B ∩ C ∩ D)ᶜ (μ := μ)
  rw [Set.union_compl_self, measure_univ, hz, zero_add] at h
  exact (not_lt_of_ge h) hcomp

/-- Self-duality transports only the two dual marginals; the final positive
probability intersection is obtained by the mixed-colour union bound. -/
theorem zhangEvent_measure_ne_zero (n : ℕ)
    (hb : ∀ s : Fin 4,
      percolationMeasure (1 / 2) (SquareArm (-(n : ℤ)) n s)ᶜ < 1 / 8 ∧
      percolationMeasure (1 / 2) (SquareArm (-(n : ℤ)) (n - 1) s)ᶜ < 1 / 8) :
    percolationMeasure (1 / 2) (ZhangEvent n) ≠ 0 := by
  have hc (s : Fin 4) : percolationMeasure (1 / 2)
      (dualEnvironment ⁻¹' SquareArm (-(n : ℤ)) (n - 1) s)ᶜ < 1 / 8 := by
    change percolationMeasure (1 / 2)
      (dualEnvironment ⁻¹' (SquareArm (-(n : ℤ)) (n - 1) s)ᶜ) < 1 / 8
    rw [half_dual_preimage_measure]
    exact (hb s).2
  exact four_events_inter_nonzero _ _ _ _ _ (hb 0).1 (hb 1).1 (hc 2) (hc 3)

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.four_events_inter_nonzero
#print axioms Q23.RepairPercolation.Harris.large_square_miss_small
