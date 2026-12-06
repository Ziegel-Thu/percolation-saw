import SoftCore
import HardCounting

/-! Elementary bounds for the actual finite weighted SAW sums.  The finite-coordinate
measurability argument is adapted from the sibling project's Q23SoftDefs. -/
open MeasureTheory
open scoped BigOperators

namespace Q23

/-- A defect set uses at most one edge per step.  Distinctness is not needed. -/
theorem soft_defect_card_le (ω : Environment) {v : Vertex} {n : ℕ}
    (γ : SAW v n) : (defectEdges ω γ).card ≤ n := by
  classical
  calc
    (defectEdges ω γ).card ≤ (walkEdges γ).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ n := by
      unfold walkEdges
      exact (Finset.card_image_le.trans (by simp))

/-- A straight walk contributes a strictly positive weight for every real penalty. -/
theorem soft_partition_pos (ω : Environment) (v : Vertex) (n : ℕ) (β : ℝ) :
    0 < softPartition ω v n β := by
  classical
  unfold softPartition
  apply Finset.sum_pos'
  · intro γ hγ
    exact (Real.exp_pos _).le
  · exact ⟨straightSAW v n, Finset.mem_univ _, Real.exp_pos _⟩

/-- Increasing the penalty decreases the finite partition sum. -/
theorem soft_partition_antitone (ω : Environment) (v : Vertex) (n : ℕ)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    softPartition ω v n β₂ ≤ softPartition ω v n β₁ := by
  classical
  unfold softPartition
  apply Finset.sum_le_sum
  intro γ hγ
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hβ) (Nat.cast_nonneg _)

theorem soft_log_antitone (ω : Environment) (v : Vertex) (n : ℕ)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    softLog ω v n β₂ ≤ softLog ω v n β₁ := by
  unfold softLog
  exact Real.log_le_log (soft_partition_pos ω v n β₂)
    (soft_partition_antitone ω v n hβ)

/-- Nonnegative penalties bound the partition sum by the total SAW count. -/
theorem soft_partition_le_saw_card (ω : Environment) (v : Vertex) (n : ℕ)
    (β : ℝ) (hβ : 0 ≤ β) :
    softPartition ω v n β ≤ (Fintype.card (SAW v n) : ℝ) := by
  classical
  unfold softPartition
  calc
    (∑ γ : SAW v n, Real.exp (-β * ((defectEdges ω γ).card : ℝ))) ≤
        ∑ _γ : SAW v n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro γ _
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (Nat.cast_nonneg _)
    _ = (Fintype.card (SAW v n) : ℝ) := by simp

/-- The straight walk alone gives a lower bound for the partition function. -/
theorem soft_partition_lower (ω : Environment) (v : Vertex) (n : ℕ)
    (β : ℝ) (hβ : 0 ≤ β) :
    Real.exp (-β * (n : ℝ)) ≤ softPartition ω v n β := by
  classical
  calc
    _ ≤ Real.exp (-β * ((defectEdges ω (straightSAW v n)).card : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast soft_defect_card_le ω (straightSAW v n))
        (neg_nonpos.mpr hβ)
    _ ≤ softPartition ω v n β := by
      unfold softPartition
      exact Finset.single_le_sum
        (fun (γ : SAW v n) _ => (Real.exp_pos (-β * ((defectEdges ω γ).card : ℝ))).le)
        (Finset.mem_univ (straightSAW v n))

/-- The coordinate set on which the actual finite sum depends. -/
noncomputable def softRelevantEdges (v : Vertex) (n : ℕ) : Finset Edge :=
  Finset.univ.biUnion fun γ : SAW v n => walkEdges γ

def softRestrict (v : Vertex) (n : ℕ) (ω : Environment) :
    {e // e ∈ softRelevantEdges v n} → Bool := fun e => ω e.1

noncomputable def softExtend (v : Vertex) (n : ℕ)
    (a : {e // e ∈ softRelevantEdges v n} → Bool) : Environment :=
  fun e => if h : e ∈ softRelevantEdges v n then a ⟨e, h⟩ else false

theorem soft_partition_factor (ω : Environment) (v : Vertex) (n : ℕ) (β : ℝ) :
    softPartition ω v n β =
      softPartition (softExtend v n (softRestrict v n ω)) v n β := by
  classical
  unfold softPartition
  apply Finset.sum_congr rfl
  intro γ _
  have hd : defectEdges ω γ =
      defectEdges (softExtend v n (softRestrict v n ω)) γ := by
    unfold defectEdges
    apply Finset.filter_congr
    intro e he
    have he' : e ∈ softRelevantEdges v n := by
      exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_univ γ, he⟩
    simp [softExtend, softRestrict, he']
  rw [hd]

theorem soft_partition_finite_range (v : Vertex) (n : ℕ) (β : ℝ) :
    (Set.range fun ω : Environment => softPartition ω v n β).Finite := by
  classical
  apply (Set.finite_range
    (fun a : ({e // e ∈ softRelevantEdges v n} → Bool) =>
      softPartition (softExtend v n a) v n β)).subset
  rintro _ ⟨ω, rfl⟩
  exact ⟨softRestrict v n ω, (soft_partition_factor ω v n β).symm⟩

theorem soft_log_finite_range (v : Vertex) (n : ℕ) (β : ℝ) :
    (Set.range fun ω : Environment => softLog ω v n β).Finite := by
  apply ((soft_partition_finite_range v n β).image Real.log).subset
  rintro _ ⟨ω, rfl⟩
  exact ⟨softPartition ω v n β, ⟨ω, rfl⟩, rfl⟩

/-- Finite-range measurable real functions are integrable under finite measures. -/
theorem soft_integrable_of_finite_range {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hm : Measurable f)
    (hf : (Set.range f).Finite) : Integrable f μ := by
  let g : MeasureTheory.SimpleFunc α ℝ := ⟨f, fun x => hm (measurableSet_singleton x), hf⟩
  exact g.integrable_of_isFiniteMeasure

theorem soft_partition_measurable (v : Vertex) (n : ℕ) (β : ℝ) :
    Measurable (fun ω : Environment => softPartition ω v n β) := by
  classical
  have hr : Measurable (softRestrict v n) := by
    exact measurable_pi_lambda _ fun e => measurable_pi_apply e.1
  have hf : Measurable (fun a : ({e // e ∈ softRelevantEdges v n} → Bool) =>
      softPartition (softExtend v n a) v n β) := measurable_of_finite _
  have heq : (fun ω : Environment => softPartition ω v n β) =
      (fun a : ({e // e ∈ softRelevantEdges v n} → Bool) =>
        softPartition (softExtend v n a) v n β) ∘ softRestrict v n := by
    funext ω
    exact soft_partition_factor ω v n β
  rw [heq]
  exact hf.comp hr

theorem soft_partition_integrable (p : ℝ) (v : Vertex) (n : ℕ) (β : ℝ) :
    Integrable (fun ω : Environment => softPartition ω v n β) (percolationMeasure p) := by
  exact soft_integrable_of_finite_range (percolationMeasure p) _
    (soft_partition_measurable v n β) (soft_partition_finite_range v n β)

theorem soft_log_measurable (v : Vertex) (n : ℕ) (β : ℝ) :
    Measurable (fun ω : Environment => softLog ω v n β) := by
  exact Real.measurable_log.comp (soft_partition_measurable v n β)

theorem softLog_integrable (p : ℝ) (v : Vertex) (n : ℕ) (β : ℝ) :
    Integrable (fun ω : Environment => softLog ω v n β) (percolationMeasure p) := by
  exact soft_integrable_of_finite_range (percolationMeasure p) _
    (soft_log_measurable v n β) (soft_log_finite_range v n β)

theorem mean_soft_log_antitone (p : ℝ) (n : ℕ)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    meanSoftLog p n β₂ ≤ meanSoftLog p n β₁ := by
  unfold meanSoftLog
  exact integral_mono (softLog_integrable p (0, 0) n β₂)
    (softLog_integrable p (0, 0) n β₁) (fun ω => soft_log_antitone ω (0, 0) n hβ)

/-- The lower half of (5.12), valid even at length zero and independent of counting. -/
theorem soft_log_lower (ω : Environment) (v : Vertex) (n : ℕ)
    (β : ℝ) (hβ : 0 ≤ β) : -β * (n : ℝ) ≤ softLog ω v n β := by
  have h := Real.log_le_log (Real.exp_pos _) (soft_partition_lower ω v n β hβ)
  simpa only [Real.log_exp, softLog] using h

theorem mean_soft_log_lower (p : ℝ) (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    -β * (n : ℝ) ≤ meanSoftLog p n β := by
  unfold meanSoftLog
  have h := integral_mono (integrable_const (-β * (n : ℝ)))
    (softLog_integrable p (0, 0) n β)
    (fun ω => soft_log_lower ω (0, 0) n β hβ)
  simpa using h

/-- The pointwise log bound with precisely the single required external counting input. -/
theorem soft_log_bounds_of_saw_card (ω : Environment) (v : Vertex) (n : ℕ) (β : ℝ)
    (hn : 1 ≤ n) (hβ : 0 ≤ β)
    (hcard : Fintype.card (SAW v n) ≤ 4 * 3 ^ (n - 1)) :
    -β * (n : ℝ) ≤ softLog ω v n β ∧
      softLog ω v n β ≤ Real.log 4 + ((n : ℝ) - 1) * Real.log 3 := by
  have hUpper : softPartition ω v n β ≤ ((4 * 3 ^ (n - 1) : ℕ) : ℝ) := by
    apply le_trans (soft_partition_le_saw_card ω v n β hβ)
    exact_mod_cast hcard
  have hLog : Real.log (((4 * 3 ^ (n - 1) : ℕ) : ℝ)) =
      Real.log 4 + ((n : ℝ) - 1) * Real.log 3 := by
    have hn' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn]
      simp
    push_cast
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
      (by positivity : (3 : ℝ) ^ (n - 1) ≠ 0), Real.log_pow, hn']
  constructor
  · have h := Real.log_le_log (Real.exp_pos _) (soft_partition_lower ω v n β hβ)
    simpa only [Real.log_exp, softLog] using h
  · change Real.log (softPartition ω v n β) ≤ _
    rw [← hLog]
    exact Real.log_le_log (soft_partition_pos ω v n β) hUpper

/-- Integrated form conditional only on the usual rooted SAW cardinality bound. -/
theorem mean_soft_log_bounds_of_saw_card (p : ℝ) (n : ℕ) (β : ℝ)
    (hn : 1 ≤ n) (hβ : 0 ≤ β)
    (hcard : Fintype.card (SAW (0, 0) n) ≤ 4 * 3 ^ (n - 1)) :
    -β * (n : ℝ) ≤ meanSoftLog p n β ∧
      meanSoftLog p n β ≤ Real.log 4 + ((n : ℝ) - 1) * Real.log 3 := by
  unfold meanSoftLog
  constructor
  · have h := integral_mono (integrable_const (-β * (n : ℝ)))
      (softLog_integrable p (0, 0) n β)
      (fun ω => (soft_log_bounds_of_saw_card ω (0, 0) n β hn hβ hcard).1)
    simpa using h
  · have h := integral_mono (softLog_integrable p (0, 0) n β)
      (integrable_const (Real.log 4 + ((n : ℝ) - 1) * Real.log 3))
      (fun ω => (soft_log_bounds_of_saw_card ω (0, 0) n β hn hβ hcard).2)
    simpa using h

/-- (5.12) and monotonicity, by actual finite weighted SAW sums and expectation. -/
theorem soft_mean_estimates : SoftMeanEstimates := by
  constructor
  · intro p β hβ n hn
    exact mean_soft_log_bounds_of_saw_card p n β hn hβ.le (saw_card_bound (0, 0) n hn)
  · intro p β₁ β₂ hβ hβ₁₂ n
    exact mean_soft_log_antitone p n hβ₁₂

end Q23

#print axioms Q23.soft_defect_card_le
#print axioms Q23.soft_partition_pos
#print axioms Q23.soft_partition_lower
#print axioms Q23.soft_partition_le_saw_card
#print axioms Q23.soft_partition_measurable
#print axioms Q23.soft_partition_integrable
#print axioms Q23.softLog_integrable
#print axioms Q23.mean_soft_log_antitone
#print axioms Q23.soft_log_lower
#print axioms Q23.mean_soft_log_lower
#print axioms Q23.soft_log_bounds_of_saw_card
#print axioms Q23.mean_soft_log_bounds_of_saw_card
#print axioms Q23.soft_mean_estimates
