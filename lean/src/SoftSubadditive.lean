import SoftConcentration
import SoftSplit
import SoftEstimates
import SoftMedianGap

open MeasureTheory
open scoped BigOperators
namespace Q23

/-- The endpoint box contains its centre, including at radius zero. -/
theorem soft_endpoint_box_nonempty (v : Vertex) (a : ℕ) :
    (softEndpointBox v a).Nonempty := by
  refine ⟨v, ?_⟩
  rcases v with ⟨v₁, v₂⟩
  change (v₁, v₂) ∈ (Finset.Icc (v₁ - (a : ℤ)) (v₁ + (a : ℤ))).product
    (Finset.Icc (v₂ - (a : ℤ)) (v₂ + (a : ℤ)))
  apply Finset.mem_product.mpr
  simp only [Finset.mem_Icc]
  constructor <;> constructor <;> omega

/-- A nonempty finite supremum of integrable real functions is integrable. -/
theorem integrable_finset_real_sup'
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (hs : s.Nonempty) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, Integrable (X i) μ) :
    Integrable (fun ω => s.sup' hs (fun i => X i ω)) μ := by
  have h : Integrable (s.sup' hs X) μ :=
    Finset.sup'_induction (p := fun f : Ω → ℝ => Integrable f μ) hs X
      (fun _ hf _ hg => hf.sup hg) hX
  convert h using 1
  funext ω
  exact (Finset.sup'_apply hs X ω).symm

/-- The actual endpoint maximum is integrable for every root and length. -/
theorem soft_endpoint_max_integrable (p β : ℝ) (v : Vertex) (a b : ℕ) :
    Integrable (fun ω : Environment => softEndpointMax ω v a b β)
      (percolationMeasure p) := by
  have h := integrable_finset_real_sup' (percolationMeasure p) (softEndpointBox v a)
    (soft_endpoint_box_nonempty v a) (fun x ω => softLog ω x b β)
    (fun x _ => softLog_integrable p x b β)
  convert h using 1
  funext ω
  exact (Finset.sup'_eq_csSup_image (softEndpointBox v a)
    (soft_endpoint_box_nonempty v a) (fun x => softLog ω x b β)).symm

/-- Exact cardinality of the integer endpoint box. -/
theorem soft_endpoint_box_card (v : Vertex) (a : ℕ) :
    (softEndpointBox v a).card = (2 * a + 1)^2 := by
  have hi (x : ℤ) : (x + (a : ℤ) + 1 - (x - (a : ℤ))).toNat = 2 * a + 1 := by
    have he : x + (a : ℤ) + 1 - (x - (a : ℤ)) = ((2 * a + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, Int.toNat_natCast]
  change ((Finset.Icc (v.1 - (a : ℤ)) (v.1 + (a : ℤ))).product
    (Finset.Icc (v.2 - (a : ℤ)) (v.2 + (a : ℤ)))).card = _
  rw [Finset.product_eq_sprod, Finset.card_product, Int.card_Icc, Int.card_Icc, hi, hi]
  ring

/-- Union bound for the actual endpoint maximum; no independence is used. -/
theorem soft_endpoint_max_tail (hc : SoftConcentrationBound)
    (p β : ℝ) (hβ : 0 < β) (v : Vertex) (a b : ℕ) (hb : 1 ≤ b)
    (t : ℝ) (ht : 0 < t) :
    (percolationMeasure p).real
        {ω : Environment | t < softEndpointMax ω v a b β - meanSoftLog p b β} ≤
      ((softEndpointBox v a).card : ℝ) *
        (8 * Real.exp (-(t ^ 2) / (32 * β ^ 2 * (b : ℝ)))) := by
  classical
  let s := softEndpointBox v a
  have hs : s.Nonempty := soft_endpoint_box_nonempty v a
  let A : Vertex → Set Environment := fun x =>
    {ω | |softLog ω x b β - meanSoftLog p b β| > t}
  have hsub : {ω : Environment | t < softEndpointMax ω v a b β - meanSoftLog p b β} ⊆
      ⋃ x ∈ s, A x := by
    intro ω hω
    have hsup : t + meanSoftLog p b β < s.sup' hs (fun x => softLog ω x b β) := by
      rw [Finset.sup'_eq_csSup_image]
      change t < softEndpointMax ω v a b β - meanSoftLog p b β at hω
      change t + meanSoftLog p b β < softEndpointMax ω v a b β
      linarith
    obtain ⟨x, hx, hlt⟩ := (Finset.lt_sup'_iff hs).mp hsup
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, ?_⟩⟩
    change t < |softLog ω x b β - meanSoftLog p b β|
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  calc
    (percolationMeasure p).real {ω : Environment |
      t < softEndpointMax ω v a b β - meanSoftLog p b β} ≤
        (percolationMeasure p).real (⋃ x ∈ s, A x) :=
          measureReal_mono hsub (measure_ne_top (percolationMeasure p) _)
    _ ≤ ∑ x ∈ s, (percolationMeasure p).real (A x) := measureReal_biUnion_finset_le s A
    _ ≤ ∑ _x ∈ s, (8 * Real.exp (-(t ^ 2) / (32 * β ^ 2 * (b : ℝ)))) := by
      apply Finset.sum_le_sum
      intro x hx
      exact hc p β hβ x b hb t ht
    _ = ((softEndpointBox v a).card : ℝ) *
        (8 * Real.exp (-(t ^ 2) / (32 * β ^ 2 * (b : ℝ)))) := by
      simp [s, mul_comm]

/-- A concrete threshold for the Gaussian tail, with a universal constant. -/
theorem soft_endpoint_threshold (β : ℝ) (hβ : 0 < β)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let N : ℝ := (a : ℝ) + b + 2
    let Q : ℝ := 32 * β^2 * (b : ℝ)
    let T : ℝ := 16 * β * Real.sqrt ((b : ℝ) * Real.log N)
    let A : ℝ := ((softEndpointBox (0, 0) a).card : ℝ) * 8
    0 < Q ∧ 0 < T ∧ A * Real.exp (-(T^2) / Q) ≤ 1 ∧ Q ≤ T^2 := by
  dsimp only
  let N : ℝ := (a : ℝ) + b + 2
  let Q : ℝ := 32 * β^2 * (b : ℝ)
  let T : ℝ := 16 * β * Real.sqrt ((b : ℝ) * Real.log N)
  let A : ℝ := ((softEndpointBox (0, 0) a).card : ℝ) * 8
  change 0 < Q ∧ 0 < T ∧ A * Real.exp (-(T^2) / Q) ≤ 1 ∧ Q ≤ T^2
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN : (4 : ℝ) ≤ N := by dsimp [N]; linarith
  have hNp : 0 < N := by linarith
  have hlog : (1 / 2 : ℝ) < Real.log N := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ N)
    have h2 := Real.log_two_gt_d9
    linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hlog0 : 0 < Real.log N := by linarith
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hT2 : T^2 = Q * (8 * Real.log N) := by
    dsimp only [T, Q]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hb0.le hlog0.le)]
    ring
  have hquot : -(T^2) / Q = -(8 * Real.log N) := by
    rw [hT2]
    field_simp
  have hN2 : (16 : ℝ) ≤ N^2 := by nlinarith
  have hN4 : (256 : ℝ) ≤ N^4 := by
    calc
      (256 : ℝ) = (16 : ℝ)^2 := by norm_num
      _ ≤ (N^2)^2 := by gcongr
      _ = N^4 := by ring
  have hN6 : (32 : ℝ) ≤ N^6 := by
    calc
      (32 : ℝ) ≤ N^4 := by linarith
      _ = N^4 * 1 := by ring
      _ ≤ N^4 * N^2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = N^6 := by ring
  have hcoeff : 0 ≤ 2 * (a : ℝ) + 1 := by positivity
  have hcoeff2 : 2 * (a : ℝ) + 1 ≤ 2 * N := by dsimp [N]; linarith
  have hsquare : (2 * (a : ℝ) + 1)^2 ≤ (2*N)^2 := by nlinarith
  have hA : A ≤ N^8 := by
    dsimp [A]
    rw [soft_endpoint_box_card]
    push_cast
    calc
      (2 * (a : ℝ) + 1)^2 * 8 ≤ 32 * N^2 := by nlinarith
      _ ≤ N^6 * N^2 := mul_le_mul_of_nonneg_right hN6 (sq_nonneg N)
      _ = N^8 := by ring
  have hexp : Real.exp (-(T^2) / Q) = (N^8)⁻¹ := by
    rw [hquot]
    have he : -(8 * Real.log N) = -Real.log (N^8) := by rw [Real.log_pow]; push_cast; ring
    rw [he, Real.exp_neg, Real.exp_log (by positivity : 0 < N^8)]
  have hcut : A * Real.exp (-(T^2) / Q) ≤ 1 := by
    rw [hexp]
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity : 0 < N^8)).2 hA
  exact ⟨hQ, hT, hcut, by rw [hT2]; nlinarith⟩

/-- (5.8) with integrability needed to pass the deterministic split to means.
The endpoint family need not be independent. -/
theorem soft_endpoint_max_bound (hc : SoftConcentrationBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p β : ℝ), 0 < β → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      Integrable (fun ω : Environment => softLog ω (0, 0) a β) (percolationMeasure p) ∧
      Integrable (fun ω : Environment => softLog ω (0, 0) (a + b) β) (percolationMeasure p) ∧
      Integrable (fun ω : Environment => softEndpointMax ω (0, 0) a b β) (percolationMeasure p) ∧
      (∫ ω : Environment, softEndpointMax ω (0, 0) a b β ∂percolationMeasure p) ≤
        meanSoftLog p b β +
          C * β * Real.sqrt ((b : ℝ) * Real.log ((a : ℝ) + b + 2)) := by
  refine ⟨32, by norm_num, ?_⟩
  intro p β hβ a b ha hb
  refine ⟨softLog_integrable p (0, 0) a β, softLog_integrable p (0, 0) (a+b) β,
    soft_endpoint_max_integrable p β (0, 0) a b, ?_⟩
  let Y : Environment → ℝ := fun ω => softEndpointMax ω (0, 0) a b β - meanSoftLog p b β
  let N : ℝ := (a : ℝ) + b + 2
  let Q : ℝ := 32 * β^2 * (b : ℝ)
  let T : ℝ := 16 * β * Real.sqrt ((b : ℝ) * Real.log N)
  let A : ℝ := ((softEndpointBox (0, 0) a).card : ℝ) * 8
  have hY : Integrable Y (percolationMeasure p) :=
    (soft_endpoint_max_integrable p β (0, 0) a b).sub (integrable_const _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hth := soft_endpoint_threshold β hβ a b ha hb
  change 0 < Q ∧ 0 < T ∧ A * Real.exp (-(T^2) / Q) ≤ 1 ∧ Q ≤ T^2 at hth
  obtain ⟨hQ, hT, hcut, hratio⟩ := hth
  have htail (t : ℝ) (ht : 0 < t) :
      (percolationMeasure p).real {ω | t < Y ω} ≤ A * Real.exp (-(t^2) / Q) := by
    simpa only [Y, A, Q, mul_assoc] using soft_endpoint_max_tail hc p β hβ (0, 0) a b hb t ht
  have hr : Q / T ≤ T := (div_le_iff₀ hT).2 (by nlinarith)
  have htwice : (∫ ω, Y ω ∂percolationMeasure p) ≤ 2*T := by
    calc
      _ ≤ T + (A * Real.exp (-(T^2) / Q)) * (Q / T) :=
        integral_le_threshold_add_exp_tail (percolationMeasure p) Y hY A Q T hA hQ hT htail
      _ ≤ T + 1 * (Q / T) := by gcongr
      _ ≤ 2*T := by linarith
  dsimp only [Y, T, N] at htwice
  rw [integral_sub (soft_endpoint_max_integrable p β (0, 0) a b) (integrable_const _)] at htwice
  simp only [integral_const, probReal_univ, one_smul] at htwice
  linarith

/-- Lemma 5.2, composed from the deterministic split and endpoint tail bound. -/
theorem soft_almost_subadditive_of_concentration
    (hconcentration : SoftConcentrationBound) : SoftAlmostSubadditive := by
  obtain ⟨C, hC, hmax⟩ := soft_endpoint_max_bound hconcentration
  refine ⟨C, hC, ?_⟩
  intro p β hβ n m hn hm
  have hsplitmean (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      meanSoftLog p (a + b) β ≤ meanSoftLog p a β + meanSoftLog p b β +
        C * β * Real.sqrt ((b : ℝ) * Real.log ((a : ℝ) + b + 2)) := by
    obtain ⟨hia, hiab, himax, hbound⟩ := hmax p β hβ a b ha hb
    have hi := integral_mono hiab (hia.add himax)
      (fun ω => soft_split ω (0, 0) a b β)
    simp only [Pi.add_apply] at hi
    rw [integral_add hia himax] at hi
    change meanSoftLog p (a + b) β ≤ meanSoftLog p a β +
      (∫ ω : Environment, softEndpointMax ω (0, 0) a b β ∂percolationMeasure p) at hi
    linarith
  by_cases hnm : n ≤ m
  · have h := hsplitmean m n hm hn
    simpa only [Nat.add_comm m n, Nat.min_eq_left hnm,
      add_comm (meanSoftLog p m β) (meanSoftLog p n β), add_comm (m : ℝ) (n : ℝ)] using h
  · have h := hsplitmean n m hn hm
    simpa only [Nat.min_eq_right (Nat.le_of_lt (lt_of_not_ge hnm))] using h

theorem soft_almost_subadditive : SoftAlmostSubadditive :=
  soft_almost_subadditive_of_concentration soft_concentration

end Q23
#print axioms Q23.soft_endpoint_box_nonempty
#print axioms Q23.integrable_finset_real_sup'
#print axioms Q23.soft_endpoint_max_integrable
#print axioms Q23.soft_endpoint_box_card
#print axioms Q23.soft_endpoint_max_tail
#print axioms Q23.soft_endpoint_threshold
#print axioms Q23.soft_endpoint_max_bound
#print axioms Q23.soft_almost_subadditive_of_concentration
#print axioms Q23.soft_almost_subadditive
