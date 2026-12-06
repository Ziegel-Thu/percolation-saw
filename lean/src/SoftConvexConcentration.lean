import SoftConvexMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Finite-dimensional probabilistic input to §5.1. The theorem below is an
explicit remaining proof obligation, NOT an authorized external axiom. -/
open MeasureTheory
namespace Q23
noncomputable section

lemma vertex_mem_cube {ι : Type} [Fintype ι] (x : ι → Bool) :
    softClosedCoords x ∈ softCube ι := by
  intro i
  change (if x i then (0 : ℝ) else 1) ∈ Set.Icc 0 1
  cases x i <;> norm_num

/-- Purely geometric sublevel separation; it does not assume concentration. -/
theorem convex_sublevel_separation {ι : Type} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (hfconv : ConvexOn ℝ (softCube ι) f)
    (L a t : ℝ) (hL : 0 < L)
    (hlip : ∀ x ∈ softCube ι, ∀ y ∈ softCube ι, |f x - f y| ≤ L * ‖x - y‖)
    (A : Set (ι → Bool)) (hA : A.Nonempty)
    (hlevel : ∀ y ∈ A, f (softClosedCoords y) ≤ a)
    (x : ι → Bool) (hx : a + t ≤ f (softClosedCoords x)) :
    t / L ≤ convexDistance x A := by
  have hsub : softClosedCoords '' A ⊆ {y ∈ softCube ι | f y ≤ a} := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨vertex_mem_cube y, hlevel y hy⟩
  have hsubHull : convexHull ℝ (softClosedCoords '' A) ⊆
      {y ∈ softCube ι | f y ≤ a} := convexHull_min hsub (hfconv.convex_le a)
  obtain ⟨y, hy⟩ := hA
  have hne : (convexHull ℝ (softClosedCoords '' A)).Nonempty :=
    ⟨softClosedCoords y, subset_convexHull ℝ _ ⟨y, hy, rfl⟩⟩
  apply (Metric.le_infDist hne).2
  intro z hz
  obtain ⟨hzCube, hzLevel⟩ := hsubHull hz
  have hl := hlip (softClosedCoords x) (vertex_mem_cube x) z hzCube
  have habs := le_abs_self (f (softClosedCoords x) - f z)
  rw [dist_eq_norm]
  apply (div_le_iff₀ hL).2
  nlinarith
/-- The completely elementary last step: a 4L shift and a median tail yield
exactly the frozen 8/32 estimate. No convexity or product structure is used. -/
theorem mean_tail_of_median_tail
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (L m t : ℝ) (hL : 0 < L) (ht : 0 < t)
    (hgap : |(∫ x, g x ∂μ) - m| ≤ 4 * L)
    (htail : ∀ r : ℝ, 0 < r → μ.real {x | |g x - m| > r} ≤
      4 * Real.exp (-(r ^ 2) / (4 * L ^ 2))) :
    μ.real {x | |g x - (∫ y, g y ∂μ)| > t} ≤
      8 * Real.exp (-(t ^ 2) / (32 * L ^ 2)) := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  by_cases hsmall : t < 8 * L
  · have hexp1 : (9 : ℝ) / 25 < Real.exp (-1) := by
      have h := Real.exp_neg_one_gt_d9
      linarith
    have hexp2 : (1 : ℝ) ≤ 8 * Real.exp (-2) := by
      have heq : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add]
        norm_num
      rw [heq]
      nlinarith [sq_nonneg (Real.exp (-1) - 9 / 25)]
    have hsq : t ^ 2 ≤ 64 * L ^ 2 := by nlinarith
    have hexponent : (-2 : ℝ) ≤ -(t ^ 2) / (32 * L ^ 2) := by
      apply (le_div_iff₀ (by positivity : 0 < 32 * L ^ 2)).2
      nlinarith
    exact (measureReal_le_one : μ.real {x | |g x - (∫ y, g y ∂μ)| > t} ≤ 1).trans
      (hexp2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by norm_num)))
  · have hlarge : 8 * L ≤ t := le_of_not_gt hsmall
    have hshift : |(∫ x, g x ∂μ) - m| ≤ t / 2 := by linarith
    have hsub : {x | |g x - (∫ y, g y ∂μ)| > t} ⊆
        {x | |g x - m| > t / 2} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      have htriangle := abs_sub_le (g x) m (∫ y, g y ∂μ)
      rw [abs_sub_comm m] at htriangle
      linarith
    have hpower : -( (t / 2) ^ 2) / (4 * L ^ 2) ≤ -(t ^ 2) / (32 * L ^ 2) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 4 * L ^ 2)
        (by positivity : 0 < 32 * L ^ 2)).2
      nlinarith [sq_nonneg t]
    have hexp := Real.exp_le_exp.mpr hpower
    have hpos : 0 ≤ Real.exp (-(t ^ 2) / (32 * L ^ 2)) := (Real.exp_pos _).le
    calc
      μ.real {x | |g x - (∫ y, g y ∂μ)| > t} ≤
          μ.real {x | |g x - m| > t / 2} := measureReal_mono hsub
      _ ≤ 4 * Real.exp (-( (t / 2) ^ 2) / (4 * L ^ 2)) := htail (t / 2) (by positivity)
      _ ≤ 8 * Real.exp (-(t ^ 2) / (32 * L ^ 2)) := by nlinarith

/-- Conditional combination; the two explicit inputs are separate, weaker
median-centered statements and do not contain the desired conclusion. -/
theorem concentration_of_median_split
    (hmedian : FiniteConvexMedianTail) (hgap : FiniteMedianMeanGap) :
    FiniteBernoulliConvexConcentration := by
  intro ι _ _ ν _ f hfcont hfconv L t hL ht hlip
  obtain ⟨m, hm⟩ := hmedian ι ν f hfcont hfconv L hL hlip
  have hg := hgap ι ν (fun x => f (softClosedCoords x)) L m hL hm
  exact mean_tail_of_median_tail (Measure.pi ν) (fun x => f (softClosedCoords x))
    L m t hL ht hg hm

/-- Exponential Markov inequality takes the stronger integral bound to tails;
no division by the probability of A is used, so zero-probability A is allowed. -/
theorem finite_convex_distance_bound_of_moment
    (hm : FiniteConvexDistanceMoment) : FiniteConvexDistanceBound := by
  intro ι _ _ ν _ A r hr
  let μ := Measure.pi ν
  let F : (ι → Bool) → ℝ := fun x => Real.exp ((convexDistance x A)^2 / 4)
  have hF : Integrable F μ := Integrable.of_finite
  have hnonneg : 0 ≤ᵐ[μ] F := Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hF (Real.exp (r^2 / 4))
  have hsub : {x : ι → Bool | r ≤ convexDistance x A} ⊆
      {x | Real.exp (r^2 / 4) ≤ F x} := by
    intro x hx
    change r ≤ convexDistance x A at hx
    apply Real.exp_le_exp.mpr
    have hd : 0 ≤ convexDistance x A := Metric.infDist_nonneg
    nlinarith
  have htail := measureReal_mono (μ := μ) hsub
  have hmarkov' : Real.exp (r^2 / 4) * μ.real {x | r ≤ convexDistance x A} ≤
      ∫ x, F x ∂μ := by
    exact (mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le).trans hmarkov
  have hmoment : μ.real A * (∫ x, F x ∂μ) ≤ 1 := hm ι ν A
  have hprod := (mul_le_mul_of_nonneg_left hmarkov' (measureReal_nonneg (μ := μ) (s := A))).trans hmoment
  have hfinal := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-(r^2) / 4)).le
  have he : Real.exp (r^2 / 4) * Real.exp (-(r^2) / 4) = 1 := by
    rw [← Real.exp_add]
    have hz : r^2 / 4 + -(r^2) / 4 = 0 := by ring
    rw [hz, Real.exp_zero]
  calc
    μ.real A * μ.real {x | r ≤ convexDistance x A} =
        (μ.real A * (Real.exp (r^2 / 4) * μ.real {x | r ≤ convexDistance x A})) *
          Real.exp (-(r^2) / 4) := by
            calc
              _ = (μ.real A * μ.real {x | r ≤ convexDistance x A}) *
                  (Real.exp (r^2 / 4) * Real.exp (-(r^2) / 4)) := by rw [he, mul_one]
              _ = _ := by ring
    _ ≤ 1 * Real.exp (-(r^2) / 4) := hfinal
    _ = _ := one_mul _

theorem finite_convex_distance_bound : FiniteConvexDistanceBound :=
  finite_convex_distance_bound_of_moment finite_convex_distance_moment

/-- Every random variable on a nonempty finite probability space has a median.
The argument uses only finite range and finite measure subadditivity. -/
theorem finite_median_general {Ω : Type} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ) :
    ∃ m : ℝ, (1 : ℝ) / 2 ≤ μ.real {x | g x ≤ m} ∧
      (1 : ℝ) / 2 ≤ μ.real {x | m ≤ g x} := by
  classical
  let V : Finset ℝ := Finset.univ.image g
  have hV : V.Nonempty := ⟨g (Classical.choice inferInstance), by simp [V]⟩
  let S : Finset ℝ := V.filter (fun a => (1 : ℝ) / 2 ≤ μ.real {x | g x ≤ a})
  have hVmax : ∀ x, g x ≤ V.max' hV := by
    intro x
    exact Finset.le_max' V (g x) (by simp [V])
  have hS : S.Nonempty := by
    refine ⟨V.max' hV, Finset.mem_filter.mpr ⟨Finset.max'_mem V hV, ?_⟩⟩
    have hset : {x | g x ≤ V.max' hV} = Set.univ := by
      ext x; simp [hVmax]
    rw [hset, probReal_univ]
    norm_num
  let m : ℝ := S.min' hS
  have hmS : m ∈ S := Finset.min'_mem S hS
  have hmlo : (1 : ℝ) / 2 ≤ μ.real {x | g x ≤ m} := (Finset.mem_filter.mp hmS).2
  have hmmin : ∀ a ∈ S, m ≤ a := fun a ha => Finset.min'_le S a ha
  let T : Finset ℝ := V.filter (fun a => a < m)
  have hbelow : μ.real {x | g x < m} ≤ (1 : ℝ) / 2 := by
    by_cases hT : T.Nonempty
    · have htmem : T.max' hT ∈ T := Finset.max'_mem T hT
      have htV : T.max' hT ∈ V := (Finset.mem_filter.mp htmem).1
      have htm : T.max' hT < m := (Finset.mem_filter.mp htmem).2
      have hset : {x | g x < m} = {x | g x ≤ T.max' hT} := by
        ext x
        simp only [Set.mem_setOf_eq]
        constructor
        · intro hx
          apply Finset.le_max' T (g x)
          exact Finset.mem_filter.mpr ⟨by simp [V], hx⟩
        · intro hx
          exact lt_of_le_of_lt hx htm
      rw [hset]
      by_contra h
      have hcross : (1 : ℝ) / 2 ≤ μ.real {x | g x ≤ T.max' hT} := le_of_lt (lt_of_not_ge h)
      have hmem : T.max' hT ∈ S := Finset.mem_filter.mpr ⟨htV, hcross⟩
      exact (not_le_of_gt htm) (hmmin _ hmem)
    · have hset : {x | g x < m} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        exact hT ⟨g x, Finset.mem_filter.mpr ⟨by simp [V], hx⟩⟩
      rw [hset, measureReal_empty]
      norm_num
  refine ⟨m, hmlo, ?_⟩
  have hunion : {x | g x < m} ∪ {x | m ≤ g x} = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact lt_or_ge (g x) m
  have htotal := measureReal_union_le (μ := μ) {x | g x < m} {x | m ≤ g x}
  rw [hunion, probReal_univ] at htotal
  linarith

/-- Ordinary median existence specialised to finite Bernoulli products. -/
theorem finite_median_exists : FiniteMedianExistence := by
  intro ι _ _ ν _ g
  exact finite_median_general (Measure.pi ν) g

/-- Geometry, a finite median and the convex-distance inequality give two tails. -/
theorem finite_convex_median_tail_of_distance
    (hdistance : FiniteConvexDistanceBound) : FiniteConvexMedianTail := by
  intro ι _ _ ν _ f _ hfconv L hL hlip
  obtain ⟨m, hmlo, hmhi⟩ := finite_median_exists ι ν (fun x => f (softClosedCoords x))
  refine ⟨m, ?_⟩
  intro r hr
  let g : (ι → Bool) → ℝ := fun x => f (softClosedCoords x)
  let A : Set (ι → Bool) := {x | g x ≤ m}
  let B : Set (ι → Bool) := {x | m + r < g x}
  let C : Set (ι → Bool) := {x | g x < m - r}
  let D : Set (ι → Bool) := {x | m ≤ g x}
  have hAprob : (1 : ℝ) / 2 ≤ (Measure.pi ν).real A := hmlo
  have hDprob : (1 : ℝ) / 2 ≤ (Measure.pi ν).real D := hmhi
  have hAnonempty : A.Nonempty :=
    nonempty_of_measureReal_ne_zero (by linarith : (Measure.pi ν).real A ≠ 0)
  have hBsub : B ⊆ {x | r / L ≤ convexDistance x A} := by
    intro x hx
    exact convex_sublevel_separation f hfconv L m r hL hlip A hAnonempty
      (fun y hy => hy) x (le_of_lt hx)
  have hrL : 0 ≤ r / L := (div_pos hr hL).le
  have hexponent : -( (r / L) ^ 2) / 4 = -(r ^ 2) / (4 * L ^ 2) := by
    field_simp
  have hB : (Measure.pi ν).real B ≤ 2 * Real.exp (-(r ^ 2) / (4 * L ^ 2)) := by
    have hd := hdistance ι ν A (r / L) hrL
    rw [hexponent] at hd
    have hs := measureReal_mono (μ := Measure.pi ν) hBsub
    have hBnonneg : 0 ≤ (Measure.pi ν).real B := measureReal_nonneg
    nlinarith
  have hC : (Measure.pi ν).real C ≤ 2 * Real.exp (-(r ^ 2) / (4 * L ^ 2)) := by
    by_cases hCne : C.Nonempty
    · have hDsub : D ⊆ {x | r / L ≤ convexDistance x C} := by
        intro x hx
        apply convex_sublevel_separation f hfconv L (m - r) r hL hlip C hCne
        · intro y hy
          exact le_of_lt hy
        · change m ≤ f (softClosedCoords x) at hx
          linarith
      have hd := hdistance ι ν C (r / L) hrL
      rw [hexponent] at hd
      have hs := measureReal_mono (μ := Measure.pi ν) hDsub
      have hCnonneg : 0 ≤ (Measure.pi ν).real C := measureReal_nonneg
      nlinarith
    · have hCempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hCne
      rw [hCempty, measureReal_empty]
      positivity
  have hsub : {x | |g x - m| > r} ⊆ B ∪ C := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_union, B, C] at *
    rcases (lt_abs.mp hx) with hupp | hlow
    · left; linarith
    · right; linarith
  calc
    (Measure.pi ν).real {x | |f (softClosedCoords x) - m| > r} ≤
        (Measure.pi ν).real (B ∪ C) := measureReal_mono hsub
    _ ≤ (Measure.pi ν).real B + (Measure.pi ν).real C := measureReal_union_le B C
    _ ≤ 4 * Real.exp (-(r ^ 2) / (4 * L ^ 2)) := by linarith

/-- Actual composition, with no authorization to add external axioms. -/
theorem finite_bernoulli_convex_concentration : FiniteBernoulliConvexConcentration :=
  concentration_of_median_split
    (finite_convex_median_tail_of_distance finite_convex_distance_bound)
    finite_median_mean_gap

end
end Q23
#print axioms Q23.finite_median_general
#print axioms Q23.finite_median_exists
#print axioms Q23.finite_convex_median_tail_of_distance
#print axioms Q23.finite_convex_distance_bound_of_moment
#print axioms Q23.finite_convex_distance_moment
#print axioms Q23.finite_convex_distance_bound
#print axioms Q23.mean_tail_of_median_tail
#print axioms Q23.concentration_of_median_split
#print axioms Q23.finite_bernoulli_convex_concentration
